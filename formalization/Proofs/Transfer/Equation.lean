module
public import Proofs.Transfer.Ascoli
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Bounded pointwise convergence suffices to pass the planar equation
to a continuous limit, even when the periods vary. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Laplacian Galerkin
open scoped Topology ContDiff Distributions

lemma weighted_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f g : X → ℝ} {B : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (F n) μ) (hb : ∀ n x, |F n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : Integrable g μ) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |g x| * B)
    (fun n => hg.aestronglyMeasurable.mul (hf n)) (hg.abs.mul_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg _)
  exact Eventually.of_forall fun x => (hl x).const_mul _

variable {V : Line} {F : ℕ → Field} {f : Field}

lemma IsUpper.limit (hV : IsUpper V) (hw : ∀ n, PositiveCell V (F n))
    (hf : Continuous f) (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hn : f ≠ 0) :
    PositiveCell V f := by
  obtain ⟨B,_,hB⟩ := hV.amplitude_cap
  have hb (n : ℕ) (x : Pt) : |F n x| ≤ B := ((hw n).2.1.le_sup _).trans (hB _ (hw n))
  have h0 : BoundedField f := ⟨B,fun x _ => le_of_tendsto (hl x).abs
    (Eventually.of_forall fun n => hb n x)⟩
  let G : ℂ × ℝ → ℝ := fun p => 2*V (coord p.1).1*p.2 - p.2*p.2
  have hG : ContDiff ℝ 1 G := by
    have hv := hV.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    exact ((contDiff_const.mul (hv.comp (contDiff_fst.comp (coord.contDiff.comp contDiff_fst)))).mul
      contDiff_snd).sub (contDiff_snd.mul contDiff_snd)
  have hc (n) : Continuous (onC (F n)) := (hw n).1.1.continuous.comp coord.continuous
  have he (φ : Test) : (∫ x, Δ (φ : ℂ → ℝ) x * onC f x) = ∫ x, φ x * G (x,onC f x) := by
    have hs {ψ : ℂ → ℝ} (h : Continuous ψ) (k : HasCompactSupport ψ) :=
      weighted_limit (μ := volume) (F := fun n => onC (F n)) (f := onC f)
        (fun n => (hc n).aestronglyMeasurable) (fun n x => hb n (coord x))
        (fun x => hl (coord x)) (h.integrable_of_hasCompactSupport k)
    have h1 := hs (ψ := Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have h2 := hs (pot_cont hV.continuous φ.continuous) (pot_supp _ φ.hasCompactSupport)
    have h3 := weighted_limit (μ := volume) (F := fun n => onC (F n * F n)) (f := onC (f*f))
      (fun n => ((hc n).mul (hc n)).aestronglyMeasurable) (B := B*B) (fun n x => by
        change |F n (coord x)*F n (coord x)| ≤ _
        rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (hb _ _))
      (fun x => (hl (coord x)).mul (hl (coord x)))
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    simp_rw [fun n => equation_test (hw n).1.1 hV.continuous φ,fun n => (hw n).A_eq] at h1
    exact (tendsto_nhds_unique h1 (h2.sub h3)).trans (collect hV.continuous hf (hf.mul hf) φ)
  have hC : Continuous (onC f) := hf.comp coord.continuous
  have h1 : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC f) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k := 1)
      hG.contDiffOn hC.continuousOn he
  have h2 : ContDiff ℝ 2 (onC f) := by
    change ContDiffOn ℝ _ (onC f) univ at h1
    norm_num [contDiffOn_univ] at h1
    exact h1
  have h3 : ContDiff ℝ 2 f := by simpa [onC,Function.comp_def] using h2.comp coord.symm.contDiff
  have hu := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hG.contDiffOn hC.continuousOn he
  rw [lap_onC h3] at hu
  have hp : DeficitPDE V f := by
    refine ⟨h3,fun x => ?_⟩
    obtain ⟨z,rfl⟩ := coord.surjective x
    have hi : lap f (coord z) = 2*V (coord z).1*f (coord z) - f (coord z)*f (coord z) :=
      hu (mem_univ z)
    linarith
  exact (hp.alternative h0 hV.continuous (fun s => (hV.pos s).le)).resolve_left hn

end Tangential

