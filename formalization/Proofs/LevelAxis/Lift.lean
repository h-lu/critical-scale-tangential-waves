module
public import Proofs.LevelAxis.Restricted

/-! Antisymmetric stationary points solve the full reflected eigenvalue equation at parameter zero. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

variable {g : Geometry} {h a y : ℝ} {R f u : Field} {w : Double} {v : Jet}
  {x : graph g.Ω}

variable (b : Setup g h R)

open TubeWeak DeformGap
variable (S : Wall.System g h u)

lemma avg_zero (v : Jet) : averageMap 0 (v,-v) = 0 := by
  change ((1+(0:ℝ))/2) • v + ((1-(0:ℝ))/2) • -v = 0
  rw [add_zero,sub_zero,smul_neg,add_neg_cancel]

lemma del (v : Jet) : delta v (-v) = v := by
  rw [delta,sub_neg_eq_add,← two_smul ℝ v,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma del_add (w : Double) (v : Jet) :
    delta (w.1+v) (w.2+ -v) = delta w.1 w.2 + v := by
  unfold delta
  rw [show w.1+v-(w.2+ -v) = w.1-w.2+(v- -v) by abel,smul_add,← delta,← delta,del]

lemma power_zero (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) : power g h u a 0 = 0 := by
  simp [power,Geometry.Q,form,Geometry.mass,sqMass]

include S in
lemma critical (hr : Restricted g h u R a v) : power g h u a v = 0 := by
  obtain ⟨x,hx⟩ := encode hr.1.1
  change Rep x v at hx
  have he := hr.2.2 v hr.1
  rw [TubeWeak.polar S hx hx] at he
  rw [power_id S hx]
  linarith only [he]

include S b in
lemma lift (hr : Restricted g h u R a v) :
    g.reflectedMode h u R 0 a (v,-v) := by
  refine ⟨hr.1,?_,fun w hw => ?_⟩
  · have hm := hr.2.1
    change 0 < mean 0 (g.mass v) (g.mass (-v))
    unfold mean
    linarith only [hm,show 0 ≤ g.mass (-v) from mass_sq_nonneg _ _]
  change g.reflectedForm h u 0 (w+(v,-v)) - a*g.reflectedMass 0 (w+(v,-v)) =
    (g.reflectedForm h u 0 w - a*g.reflectedMass 0 w) +
    (g.reflectedForm h u 0 (v,-v) - a*g.reflectedMass 0 (v,-v))
  rw [LevelSplit.blocks S (b.add hw hr.1),LevelSplit.blocks S hw,LevelSplit.blocks S hr.1,
    map_add,avg_zero,add_zero,power_zero]
  simp only [Prod.fst_add,Prod.snd_add,del_add,del,hr.2.2 _ (anti b hw)]
  ring

include b S in
theorem negative (hf : ¬ AntiNonneg g h u R) :
    ∃ a : ℝ, a < 0 ∧ ∃ v, g.reflectedMode h u R 0 a (v,-v) ∧ g.Q h u v = a*g.mass v ∧
      0 < g.mass v := by
  obtain ⟨a,ha,v,hv⟩ := minimum b S hf
  exact ⟨a,ha,v,lift b S hv,sub_eq_zero.mp (critical S hv),hv.2.1⟩

end Tangential.LevelAxis
