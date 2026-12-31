module
public import Proofs.Continuation.Speed

/-! Work on the full real graph space. Projecting the nonlinear correction
ensures that every zero is even, with identity on the odd directions. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Switching.Low
open scoped Topology
variable {c : Cells} {T : ℝ} (b : Frame c T) {x y : H T}

lemma reflect_twice (x : H T) : b.act .reverse (b.act .reverse x) = x := by
  apply b.B_injective
  dsimp only
  rw [b.act_B,b.act_B]
  ext p
  simp [Turn.field,stretch_apply]

lemma even_iff (x : H T) : EvenZ (b.B x) ↔ b.act .reverse x = x := by
  rw [← b.B_injective.eq_iff]
  rw [b.act_B]
  constructor
  · intro h
    ext ⟨s,z⟩
    simpa only [Turn.field,stretch_apply,neg_one_mul] using h s z
  intro h s z
  simpa only [Turn.field,stretch_apply,neg_one_mul] using congrFun h (s,z)

def evenPart : H T →L[ℝ] H T :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + b.act .reverse)

lemma evenPart_apply (x : H T) : b.evenPart x = (2:ℝ)⁻¹ • (x+b.act .reverse x) := rfl

lemma evenPart_fixed (x : H T) : b.act .reverse (b.evenPart x) = b.evenPart x := by
  rw [evenPart_apply,map_smul,map_add,b.reflect_twice,add_comm]

lemma evenPart_of_fixed (h : b.act .reverse x = x) : b.evenPart x = x := by
  rw [evenPart_apply,h,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma evenPart_prod (hx : b.act .reverse x = x) (hy : b.act .reverse y = y) :
    b.evenPart (b.prod x y) = b.prod x y :=
  b.evenPart_of_fixed (by rw [← b.act_prod,hx,hy])

lemma evenPart_angular (h : b.act .reverse x = x) :
    b.evenPart (b.angularOp x) = b.angularOp x :=
  b.evenPart_of_fixed (by rw [← b.act_angular,h])

def axisValue := (b.lines.sample 0).comp b.B

lemma axisValue_eq (x : H T) : b.axisValue x = c.signal (b.B x) 0 := rfl

def axisEq (q : ℝ × ℝ × H T) : ℝ × H T := (b.axisValue q.2.2-q.1,
  q.2.2 - b.evenPart (b.prod q.2.2 q.2.2 - (q.2.1^2-1) • b.angularOp q.2.2))

lemma axisEq_iff (u r : ℝ) (x : H T) :
    b.axisEq (u,r,x) = 0 ↔ b.axisValue x = u ∧ EvenZ (b.B x) ∧ b.equationMap r x = 0 := by
  rw [axisEq,Prod.mk_eq_zero,sub_eq_zero,sub_eq_zero,b.even_iff,equationMap,principal_apply,
    sub_eq_zero,← eq_sub_iff_add_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have he : b.act .reverse x = x := (congrArg _ h).trans ((b.evenPart_fixed _).trans h.symm)
    rw [map_sub,map_smul,b.evenPart_prod he he,b.evenPart_angular he] at h
    exact ⟨he,h⟩
  rintro ⟨he,h⟩
  rw [map_sub,map_smul,b.evenPart_prod he he,b.evenPart_angular he,h.symm]

lemma axisEq_analytic (p : ℝ × ℝ × H T) : AnalyticAt ℝ b.axisEq p := by
  have hx := (analytic_snd p.2).comp (analytic_snd p)
  have hr := (analytic_fst p.2).comp (analytic_snd p)
  have hp := (b.prod.analyticAt_bilinear _).comp (hx.prod hx)
  have ha := ((hr.pow 2).sub (show AnalyticAt ℝ (fun _ : ℝ × ℝ × H T => (1:ℝ)) p from analyticAt_const)).smul
    ((b.angularOp.analyticAt _).comp hx)
  exact (((b.axisValue.analyticAt _).comp hx).sub (analytic_fst _)).prod
    (hx.sub ((b.evenPart.analyticAt _).comp (hp.sub ha)))

end Tangential.Galerkin.Frame
