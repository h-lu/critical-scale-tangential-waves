module
public import Proofs.GrowingCone.Tail

/-! A tail inequality at rate three is enough for the scalar comparison, even for growth near the endpoint. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

variable {f g : Line} {ρ B : ℝ}

lemma compare (h : ∀ z, HasDerivAt f (g z) z) (hp : ∀ z, 0 < f z → 0 < g z)
    (hg : ∃ C, ∀ z, f z ≤ C*exp (ρ*|z|)) (hr : ρ < 3)
    (hb : ∀ z, B ≤ z → 3*f z ≤ g z) (x : ℝ) : f x ≤ 0 := by
  by_contra! hx
  let y := max x B
  have hy : 0 < f y := hx.trans_le (no_decrease h hp hx (le_max_left _ _))
  have he : 0 < rescale f 3 y := mul_pos (exp_pos _) hy
  have hd := rescale_deriv h 3
  have hm : MonotoneOn (rescale f 3) (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (continuous_iff_continuousAt.mpr
      fun z => (hd z).continuousAt).continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    rw [(hd z).deriv]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hb z (interior_subset hz)))
  obtain ⟨C,hC⟩ := hg
  have hl : Tendsto (fun z => (ρ-3)*z) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hr)).mpr tendsto_id
  have hk : Tendsto (fun z => C*exp ((ρ-3)*z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_exp_atBot.comp hl).const_mul C
  obtain ⟨z,hz,hz₀,hzy⟩ := ((hk.eventually (gt_mem_nhds he)).and
    ((eventually_ge_atTop 0).and (eventually_ge_atTop y))).exists
  have hyb : B ≤ y := le_max_right _ _
  refine hz.not_ge ((hm hyb (hyb.trans hzy) hzy).trans ?_)
  have hu := mul_le_mul_of_nonneg_left (hC z) (exp_pos (-3*z)).le
  rw [abs_of_nonneg hz₀,mul_left_comm,← exp_add,show -3*z+ρ*z = (ρ-3)*z by ring] at hu
  exact hu

lemma propagate (h : ∀ z, HasDerivAt f (g z) z) (hf : ∀ z, f z ≤ 0)
    (hb : ∀ z, 3*f z ≤ g z) {x y : ℝ} (hx : f x = 0) (hy : x ≤ y) :
    f y = 0 ∧ g y = 0 := by
  have hd := rescale_deriv h 3
  have hm : Monotone (rescale f 3) := by
    apply monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    intro z
    rw [(hd z).deriv]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hb z))
  have hh := hm hy
  rw [rescale,rescale,hx,mul_zero] at hh
  have he := (hf y).antisymm (nonneg_of_mul_nonneg_right hh (exp_pos _))
  have hmax : IsLocalMax f y := Eventually.of_forall fun x => (hf x).trans_eq he.symm
  exact ⟨he,((h y).deriv.symm.trans hmax.deriv_eq_zero)⟩

end Tangential.GrowingCone

