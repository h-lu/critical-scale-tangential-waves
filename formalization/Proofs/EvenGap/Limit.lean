module
public import Proofs.EvenGap.Mode
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Limits of normalized even eigenfields as the spectral parameter tends to zero. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Laplacian Galerkin
open scoped Distributions

variable {c : Cells} {W f : ℕ → Field} {T a : ℕ → ℝ} {p : ℕ → Pt} {V g : Field}

lemma limit (hc : c.Lines) (hw : ∀ n, PositiveCell c.upper (W n)) (ha : ∀ n, |a n| ≤ 1)
    (hd : ∀ n, Peak c (W n) (T n) (a n) (f n) (p n))
    (hp : PositiveCell c.upper V) (hv : Tendsto W atTop (𝓝 V)) (ha' : Tendsto a atTop (𝓝 0))
    (hg : Continuous g) (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    EvenZ g ∧ BoundedField g ∧ SlowJacobi (c.U V) g := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hV := hc.isUpper
  obtain ⟨B,_,hB⟩ := hV.amplitude_cap
  have hb : BoundedField g := ⟨1,fun x _ => le_of_tendsto (hl x).abs
    (Eventually.of_forall fun n => (hd n).bound x trivial)⟩
  refine ⟨fun s z => ?_,hb,?_⟩
  · exact tendsto_nhds_unique ((hl (s,-z)).congr fun n => (hd n).even s z) (hl (s,z))
  let Y : ℕ → Field := fun n q => W n q + W n q + a n
  have hY (n) : Continuous (Y n) :=
    ((hw n).1.1.continuous.add (hw n).1.1.continuous).add continuous_const
  have hY' (x) : Tendsto (fun n => Y n x) atTop (𝓝 ((V+V) x)) := by
    have h := tendsto_pi_nhds.mp hv x
    simpa only [add_zero,Pi.add_apply] using (h.add h).add ha'
  let G : ℂ × ℝ → ℝ := fun p => 2*c.upper (coord p.1).1*p.2 -
    (V (coord p.1)+V (coord p.1))*p.2
  have hG : ContDiff ℝ 1 G := by
    have hv := hV.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hQ := (hp.1.1.of_le (show (1:ℕ∞ω) ≤ 2 by decide)).comp
      (coord.contDiff.comp (contDiff_fst (F:=ℝ)))
    exact ((contDiff_const.mul (hv.comp (contDiff_fst.comp (coord.contDiff.comp contDiff_fst)))).mul
      contDiff_snd).sub ((hQ.add hQ).mul contDiff_snd)
  have he (φ : Test) : (∫ x, Δ (φ : ℂ → ℝ) x * onC g x) = ∫ x, φ x * G (x,onC g x) := by
    have hs {ψ : ℂ → ℝ} := growing_test (ψ:=ψ) ht (fun n => (hd n).reg.continuous) (fun n x _ => (hd n).bound x trivial) hl
    have h1 := hs (ψ:=Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have h2 := hs (pot_cont hV.continuous φ.continuous) (pot_supp _ φ.hasCompactSupport)
    have h3 := growing_test (D:=fun n => Y n * f n) (f:=(V+V)*g) (B:=B+B+1) ht
      (fun n => (hY n).mul (hd n).reg.continuous) (fun n x _ => by
        rw [Pi.mul_apply,abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) ((hd n).bound x trivial)).trans
        have h := ((hw n).2.1.le_sup x).trans (hB _ (hw n))
        exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h h)) (ha n)))
      (fun x => (hY' x).mul (hl x)) φ.continuous φ.hasCompactSupport
    have hu' (n) : A c.upper (f n) = Y n * f n := by
      ext x
      simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,
        (hd n).eq,Cells.U,Pi.sub_apply,Y]
      ring
    simp_rw [fun n => equation_test (hd n).reg hV.continuous φ,hu'] at h1
    exact (tendsto_nhds_unique h1 (h2.sub h3)).trans
      (collect hV.continuous hg ((hp.1.1.continuous.add hp.1.1.continuous).mul hg) φ)
  have hC : Continuous (onC g) := hg.comp coord.continuous
  have h1 : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC g) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k:=1)
      hG.contDiffOn hC.continuousOn he
  have h2 : ContDiff ℝ 2 (onC g) := by
    change ContDiffOn ℝ _ (onC g) univ at h1
    norm_num [contDiffOn_univ] at h1
    exact h1
  have h3 : ContDiff ℝ 2 g := by simpa [onC,Function.comp_def] using h2.comp coord.symm.contDiff
  have hu' := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hG.contDiffOn hC.continuousOn he
  rw [lap_onC h3] at hu'
  refine ⟨h3,fun x => ?_,hb.subexp⟩
  obtain ⟨z,rfl⟩ := coord.surjective x
  have hi : lap g (coord z) = 2*c.upper (coord z).1*g (coord z) -
      (V (coord z)+V (coord z))*g (coord z) := hu' (mem_univ z)
  simp only [Cells.U,Pi.sub_apply,liftLine]
  linear_combination -hi


end Tangential.EvenGap

