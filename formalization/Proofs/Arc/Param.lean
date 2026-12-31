module
public import Proofs.Arc.Inverse
public import TauCeti.Analysis.Calculus.PeriodicDeriv

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma mag_nonnegative (p : Pt) : 0 ≤ mag p := Real.sqrt_nonneg _

lemma mag_scale (a : ℝ) (p : Pt) : mag (a • p) = |a| * mag p := by
  have h : mag (a • p) ^ 2 = (|a| * mag p)^2 := by
    rw [mag_sq,mul_pow,sq_abs,mag_sq]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (mag_nonnegative _) (mul_nonneg (abs_nonneg _) (mag_nonnegative _))).mp h

lemma mag_dot (p : Pt) : dot2 p p = mag p ^ 2 := by
  rw [mag_sq,dot2,← sq,← sq]

lemma unit_scale (p : Pt) (hp : 0 < mag p) : mag ((mag p)⁻¹ • p) = 1 := by
  rw [mag_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma speed_smooth {f : ℝ → Pt} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < mag (deriv f x)) :
    ContDiff ℝ ∞ (mag ∘ deriv f) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  exact ((hd.fst.mul hd.fst).add (hd.snd.mul hd.snd)).sqrt
    (fun t => (Real.sqrt_pos.mp (hp t)).ne')

theorem parametrize {f : ℝ → Pt} (hf : ContDiff ℝ ∞ f) (ht : Function.Periodic f 1)
    (hp : ∀ x, 0 < mag (deriv f x)) (hs : ∀ t u, f t = f u ↔ SameAngle 1 t u) :
    ∃ (γ : ℝ → Pt) (L : ℝ), range γ = range f ∧ 0 < L ∧ ContDiff ℝ ∞ γ ∧
      Function.Periodic γ L ∧ (∀ x y, γ x = γ y ↔ SameAngle L x y) ∧
      ∀ y, mag (deriv γ y) = 1 := by
  let v : Line := mag ∘ deriv f
  have hv : ContDiff ℝ ∞ v := speed_smooth hf hp
  have hw : Function.Periodic v 1 := (Function.Periodic.deriv ht).comp mag
  have hL : 0 < length v 1 := length_positive hv.continuous hp zero_lt_one
  obtain ⟨k,hk,hk',hd,he,hh⟩ := length_inverse hv hp zero_lt_one hw
  refine ⟨f ∘ k,length v 1,?_,hL,hf.comp hd,?_,?_,?_⟩
  · exact hk.surjective.range_comp f
  · intro t
    simp only [Function.comp_apply,hh,ht (k t)]
  · intro x y
    exact (hs _ _).trans (relabel_angle zero_lt_one hL hk' hh hv.continuous hw x y)
  intro y
  rw [(((hf.differentiable (by simp) (k y)).hasDerivAt).scomp y (he y)).deriv]
  exact unit_scale _ (hp _)

end Tangential.Arc
