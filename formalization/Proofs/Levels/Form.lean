module
public import Proofs.Levels.Infinite

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- The shifted form acts on the entire Neumann energy space. -/
structure System (g : Geometry) (h : ℝ) (u : Field) where
  dom : Domain g.Ω
  nonempty : g.Ω.Nonempty
  positive : 0 < h
  smooth : ContDiffOn ℝ ∞ (g.potential h u) g.closed
  w : SupField
  eq : EqOn (w : Field) (g.potential h u) g.closed

variable {g : Geometry} {u : Field} {h : ℝ}

lemma system_of_smooth (hg : g.Admissible) (hh : 0 < h)
    (hs : ContDiffOn ℝ ∞ (g.potential h u) g.closed) : Nonempty (System g h u) := by
  obtain ⟨w,hw⟩ := bounded_extension (domain hg) hs.continuousOn
  exact ⟨domain hg,hg.connected.nonempty,hh,hs,w,hw⟩

namespace System
variable (b : System g h u)

def offset := h^2 + ‖b.w‖

def op : graph g.Ω →L[ℝ] graph g.Ω :=
  h^2 • ContinuousLinearMap.id ℝ _ +
    (inverse g.Ω).comp ((mult b.w + ‖b.w‖ • ContinuousLinearMap.id ℝ _).comp (J g.Ω))

def B : graph g.Ω →L[ℝ] graph g.Ω →L[ℝ] ℝ := (innerSL ℝ (E:=graph g.Ω)).comp b.op

lemma apply (x y : graph g.Ω) :
    b.B x y = h^2 * ⟪x,y⟫ + ⟪mult b.w (J g.Ω x),J g.Ω y⟫ + ‖b.w‖ * ⟪J g.Ω x,J g.Ω y⟫ := by
  change ⟪h^2 • x + inverse g.Ω (mult b.w (J g.Ω x) + ‖b.w‖ • J g.Ω x),y⟫ = _
  have hx : ⟪h^2 • x,y⟫ = h^2 * ⟪x,y⟫ := real_inner_smul_left x y _
  rw [inner_add_left,hx,inverse_pair,inner_add_left,real_inner_smul_left,add_assoc]

lemma components (x y : graph g.Ω) :
    b.B x y = h^2 * (⟪X g.Ω x,X g.Ω y⟫ + ⟪Y g.Ω x,Y g.Ω y⟫) +
      ⟪mult b.w (J g.Ω x),J g.Ω y⟫ + b.offset * ⟪J g.Ω x,J g.Ω y⟫ := by
  rw [b.apply,graph_inner,offset];ring

lemma symm (x y : graph g.Ω) : b.B x y = b.B y x := by
  rw [b.apply,b.apply,mult_pair,real_inner_comm (mult b.w (J g.Ω y)),real_inner_comm y x,
    real_inner_comm (J g.Ω y)]

lemma coercive : IsCoercive b.B := by
  refine ⟨h^2,sq_pos_of_pos b.positive,fun x => ?_⟩
  rw [b.apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hm := (neg_le_abs ⟪mult b.w (J g.Ω x),J g.Ω x⟫).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (mult_norm _ _) (norm_nonneg _)))
  linarith only [hm]

lemma coeff {v : H g.Ω} {f : Field} (hv : ⇑v =ᵐ[μ g.Ω] f) :
    ⇑(mult b.w v) =ᵐ[μ g.Ω] g.potential h u * f := by
  filter_upwards [mult_rep b.w hv,ae_restrict_mem b.dom.opened.measurableSet] with z he hz
  rw [he,Pi.mul_apply,Pi.mul_apply,b.eq (subset_closure hz)]

end System

end Tangential.Wall
