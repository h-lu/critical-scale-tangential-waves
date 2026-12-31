module
public import Proofs.Long.Ascoli
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Compactly supported tests see only the part of the strip on which
the normalization controls the field. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Laplacian Galerkin
open scoped Topology ContDiff Distributions
variable {c : Cells} {D W Y : ℕ → Field} {T : ℕ → ℝ} {f : Field}

lemma growing_test {ψ : ℂ → ℝ} {B : ℝ} (ht : Tendsto T atTop atTop)
    (hd : ∀ n, Continuous (D n)) (hb : ∀ n, Uniform (window (T n)) (D n) B)
    (hl : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (f x)))
    (h : Continuous ψ) (k : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, ψ x * onC (D n) x) atTop (𝓝 (∫ x, ψ x * onC f x)) := by
  obtain ⟨R,hR⟩ := k.isCompact.bddAbove_image
    (continuous_snd.comp coord.continuous).abs.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |ψ x| * B)
    (Eventually.of_forall fun n =>
      (h.mul ((hd n).comp coord.continuous)).aestronglyMeasurable) ?_
    ((h.integrable_of_hasCompactSupport k).abs.mul_const _)
    (Eventually.of_forall fun x => (hl (coord x)).const_mul _)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*R))] with n hn
  filter_upwards with x
  by_cases hx : x ∈ tsupport ψ
  · have hh : |(coord x).2| ≤ R := hR (mem_image_of_mem _ hx)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n (coord x)
      (show |(coord x).2| ≤ T n / 2 by linarith)) (abs_nonneg _)
  have h0 : ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  simp [h0]

lemma WaveEnd.tendsto (hc : c.Lines) (hq : c.PulseStatement)
    (ht : Tendsto T atTop atTop) (hw : ∀ n, WaveEnd c (T n) (W n)) :
    Tendsto W atTop (𝓝 c.Q) := by
  by_contra hn
  obtain ⟨S,hS,hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp hb
  have h (n) : Wave c.upper (W (a n)) (T (a n)) :=
    (hw _).resolve_right fun he => ha' n (he.symm ▸ mem_of_mem_nhds hS)
  obtain ⟨i,hi⟩ := ((hc.long_wave hq (F:=W ∘ a) h (ht.comp ha)).eventually hS).exists
  exact ha' _ hi

lemma ChordField.limit (hc : c.Lines) (hq : c.PulseStatement)
    (ht : Tendsto T atTop atTop) (hd : ∀ n, ChordField c (T n) (W n) (Y n) (D n))
    (hu : ∀ n, Uniform (window (T n)) (D n) 1) (hf : Continuous f)
    (hl : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (f x))) :
    EvenZ f ∧ BoundedField f ∧ SlowJacobi (c.U c.Q) f := by
  have hq' := ((hq.2.1 _).mpr rfl).1.1
  have hV := hc.isUpper
  obtain ⟨B,_,hB⟩ := hV.amplitude_cap
  have hb : BoundedField f := by
    refine ⟨1,fun x _ => le_of_tendsto (hl x).abs ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop (2*|x.2|))] with n hn
    exact hu n _ (show |x.2| ≤ T n / 2 by linarith)
  refine ⟨fun s z => ?_,hb,?_⟩
  · exact tendsto_nhds_unique ((hl (s,-z)).congr fun n => (hd n).even s z) (hl (s,z))
  let G : ℂ × ℝ → ℝ := fun p => 2*c.upper (coord p.1).1*p.2 -
    (c.Q (coord p.1)+c.Q (coord p.1))*p.2
  have hG : ContDiff ℝ 1 G := by
    have hv := hV.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hQ := (hq'.1.1.of_le (show (1:ℕ∞ω) ≤ 2 by decide)).comp
      (coord.contDiff.comp (contDiff_fst (F:=ℝ)))
    exact ((contDiff_const.mul (hv.comp (contDiff_fst.comp (coord.contDiff.comp contDiff_fst)))).mul
      contDiff_snd).sub ((hQ.add hQ).mul contDiff_snd)
  have hw := tendsto_pi_nhds.mp (WaveEnd.tendsto hc hq ht fun n => (hd n).left)
  have hy := tendsto_pi_nhds.mp (WaveEnd.tendsto hc hq ht fun n => (hd n).right)
  have he (φ : Test) : (∫ x, Δ (φ : ℂ → ℝ) x * onC f x) = ∫ x, φ x * G (x,onC f x) := by
    have hs {ψ : ℂ → ℝ} := growing_test (ψ:=ψ) ht (fun n => (hd n).reg.continuous) hu hl
    have h1 := hs (ψ:=Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have h2 := hs (pot_cont hV.continuous φ.continuous) (pot_supp _ φ.hasCompactSupport)
    have h3 := growing_test (D:=fun n => (W n+Y n)*D n) (f:=(c.Q+c.Q)*f)
      (B:=B+B) ht (fun n => ((((hd n).left.cell hq).1.1.continuous.add
        ((hd n).right.cell hq).1.1.continuous).mul (hd n).reg.continuous)) (fun n x hx => by
        simp only [Pi.mul_apply,Pi.add_apply,abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hu n x hx)).trans
        exact (abs_add_le ..).trans (add_le_add
          ((((hd n).left.cell hq).2.1.le_sup _).trans (hB _ ((hd n).left.cell hq)))
          ((((hd n).right.cell hq).2.1.le_sup _).trans (hB _ ((hd n).right.cell hq)))))
      (fun x => ((hw x).add (hy x)).mul (hl x)) φ.continuous φ.hasCompactSupport
    have hu' (n) : A c.upper (D n) = (W n+Y n)*D n := by
      ext x
      simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,
        (hd n).eq,chord]
      ring
    simp_rw [fun n => equation_test (hd n).reg hV.continuous φ,hu'] at h1
    exact (tendsto_nhds_unique h1 (h2.sub h3)).trans
      (collect hV.continuous hf ((hq'.1.1.continuous.add hq'.1.1.continuous).mul hf) φ)
  have hC : Continuous (onC f) := hf.comp coord.continuous
  have h1 : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC f) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k:=1)
      hG.contDiffOn hC.continuousOn he
  have h2 : ContDiff ℝ 2 (onC f) := by
    change ContDiffOn ℝ _ (onC f) univ at h1
    norm_num [contDiffOn_univ] at h1
    exact h1
  have h3 : ContDiff ℝ 2 f := by simpa [onC,Function.comp_def] using h2.comp coord.symm.contDiff
  have hu' := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hG.contDiffOn hC.continuousOn he
  rw [lap_onC h3] at hu'
  refine ⟨h3,fun x => ?_,hb.subexp⟩
  obtain ⟨z,rfl⟩ := coord.surjective x
  have hi : lap f (coord z) = 2*c.upper (coord z).1*f (coord z) -
      (c.Q (coord z)+c.Q (coord z))*f (coord z) := hu' (mem_univ z)
  simp only [Cells.U,Pi.sub_apply,liftLine]
  linear_combination -hi

end Tangential
