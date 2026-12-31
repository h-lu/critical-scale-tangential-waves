module
public import Proofs.Flat.Coefficient

/-! In graph coordinates the gradient has components u₁ − a u₂
and u₂. Adding the mass term gives a coercive operator on the full
form domain up to the boundary. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma invertible_of_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) {B : ℝ} (hp : 0 < B)
    (h : ∀ u, ‖u‖^2 ≤ B*⟪A u,u⟫) : Function.Bijective A := by
  let b := (innerSL ℝ (E:=E)).comp A
  have hb : IsCoercive b := by
    refine ⟨B⁻¹,inv_pos.mpr hp,fun u => ?_⟩
    change B⁻¹*‖u‖*‖u‖ ≤ ⟪A u,u⟫
    rw [mul_assoc,← sq,inv_mul_le_iff₀ hp]
    exact h u
  have he : ⇑A = ⇑hb.continuousLinearEquivOfBilin := by
    funext u
    symm
    apply ext_inner_right ℝ
    intro v
    exact hb.continuousLinearEquivOfBilin_apply u v
  rw [he]
  exact hb.continuousLinearEquivOfBilin.bijective

def tangent (a : SupField) : V →L[ℝ] M := x - (mult a).comp y

def form (a : SupField) : V →L[ℝ] V :=
  (dual j).comp j + (dual x).comp (tangent a) +
    (dual y).comp (y - (mult a).comp (tangent a))

lemma tangent_apply (a : SupField) (u : V) : tangent a u = x u - mult a (y u) := rfl

lemma form_pair (a : SupField) (u v : V) :
    ⟪form a u,v⟫ = ⟪j u,j v⟫ + ⟪tangent a u,tangent a v⟫ + ⟪y u,y v⟫ := by
  change ⟪dual j (j u)+dual x (tangent a u)+dual y (y u-mult a (tangent a u)),v⟫ = _
  rw [inner_add_left,inner_add_left,dual_apply,dual_apply,dual_apply,inner_sub_left,mult_pair,
    tangent_apply a v,inner_sub_right]
  ring

lemma lower (a : SupField) (u : V) : ‖u‖^2 ≤ (2+2*‖a‖^2) * ⟪form a u,u⟫ := by
  have hx : ‖x u‖ ≤ ‖tangent a u‖ + ‖a‖*‖y u‖ :=
    (norm_le_norm_sub_add _ (mult a (y u))).trans (add_le_add le_rfl (mult_norm ..))
  have ht : ‖x u‖^2 ≤ 2*‖tangent a u‖^2 + 2*‖a‖^2*‖y u‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (‖tangent a u‖-‖a‖*‖y u‖)]
  rw [form_pair,graph_norm,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  change ‖j u‖ ^ 2 + (‖x u‖ ^ 2 + ‖y u‖ ^ 2) ≤ _
  linarith only [ht,sq_nonneg ‖j u‖,sq_nonneg ‖y u‖,sq_nonneg (‖a‖*‖tangent a u‖),
    sq_nonneg (‖a‖*‖j u‖)]

lemma plain_bijective {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E → E) (ha : ∀ x y, A (x+y) = A x+A y)
    (hs : ∀ (r : ℝ) x, A (r • x) = r • A x) (hc : Continuous A) {B : ℝ} (hp : 0 < B)
    (h : ∀ u, ‖u‖^2 ≤ B*⟪A u,u⟫) : Function.Bijective A :=
  invertible_of_lower (E:=E) ⟨⟨⟨A,ha⟩,hs⟩,hc⟩ hp h

lemma graph_bijective {S : Set Pt} (A : graph S →L[ℝ] graph S) {B : ℝ} (hp : 0 < B)
    (h : ∀ u, ‖u‖^2 ≤ B*⟪A u,u⟫) : Function.Bijective A :=
  plain_bijective (E:=graph S) (fun u => A u) (map_add A) (map_smul A) A.continuous hp h

lemma bijective (a : SupField) : Function.Bijective (form a) :=
  graph_bijective (S:=D) (form a) (by positivity : 0 < 2+2*‖a‖^2) (lower a)

lemma invertible (a : SupField) : (form a).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective (form a) (LinearMap.ker_eq_bot.mpr (bijective a).1) (LinearMap.range_eq_top.mpr (bijective a).2),rfl⟩

lemma form_smooth : ContDiff ℝ ∞ form := by
  have hm : ContDiff ℝ ∞ (mult (S:=D)) := mult.contDiff
  have ht : ContDiff ℝ ∞ tangent := contDiff_const.sub (hm.clm_comp contDiff_const)
  exact (contDiff_const.add (contDiff_const.clm_comp ht)).add
    (contDiff_const.clm_comp (contDiff_const.sub (hm.clm_comp ht)))

lemma form_inverse : ContDiff ℝ ∞ (fun a => (form a).inverse) :=
  contDiff_iff_contDiffAt.mpr fun a =>
    (invertible a).contDiffAt_map_inverse.comp a form_smooth.contDiffAt

end Tangential.Wall.Flat
