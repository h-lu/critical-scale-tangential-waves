module
public import Proofs.PhaseEven.Center

/-! Lifting a flat remainder by the action radius gives a smooth function on both sides of the axis. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

def differentialMap (f : ℝ × E → ℝ) (z : ℝ × E) :=
  (fderiv ℝ f (root z)).comp
    (((root z).1⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E))

lemma differential_apply (v z : ℝ × E) :
    differentialMap f z v = lift (tangent f v) z := by
  change fderiv ℝ f (root z) ((root z).1⁻¹*v.1,v.2) =
    fderiv ℝ f (root z) (v.1/(root z).1,v.2)
  rw [div_eq_inv_mul]

lemma positive_lift (ht : 0 < x.1) (hf : DifferentiableAt ℝ f (root x)) :
    HasFDerivAt (lift f) (differentialMap f x) x := by
  have he := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).const_mul 2).sqrt (mul_pos two_pos ht).ne'
  have hh : (1 / (2 * √(2*x.1))) * 2 = (root x).1⁻¹ := by
    change _ = (√(2*x.1))⁻¹
    rw [one_div,mul_inv]; ring
  rw [smul_smul,hh] at he
  exact hf.hasFDerivAt.comp x (he.prodMk hasFDerivAt_snd)

lemma Vanish.near (h : Vanish f p) :
    ∀ᶠ x in 𝓝 ((0:ℝ),p), HasFDerivAt (lift f) (differentialMap f x) x := by
  obtain ⟨g,hg,hfg⟩ := h 4
  have he : f =ᶠ[𝓝 ((0:ℝ),p)] (fun x => x.1^4*g x) := hfg
  have ht : Tendsto root (𝓝 ((0:ℝ),p)) (𝓝 (0,p)) := by
    simpa [root] using (root_cont.tendsto ((0:ℝ),p))
  filter_upwards [ht.eventually he.eventuallyEq_nhds,
    ht.eventually ((h.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
    ht.eventually ((hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with x he hf hg
  rcases le_or_gt x.1 0 with hx|hx
  · have hd := hg.differentiableAt one_ne_zero
    rw [differentialMap,zero_diff x hx hd he,ContinuousLinearMap.zero_comp]
    exact zero_lift hx hd.continuousAt he
  exact positive_lift hx (hf.differentiableAt one_ne_zero)

theorem Vanish.lift_smooth [FiniteDimensional ℝ E] (h : Vanish f p) :
    ContDiffAt ℝ ∞ (lift f) (0,p) := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,h.near,fun _ hv => (HasFDerivAt.continuousAt hv).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨differentialMap f,⟨_,h.near,fun _ hx => hx⟩,?_⟩
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    simp only [differential_apply]
    exact (ih (h.tangent v)).contDiffWithinAt

end Tangential.PhaseEven
