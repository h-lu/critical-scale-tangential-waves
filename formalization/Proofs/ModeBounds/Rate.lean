module
public import Proofs.ModeMoment.Slope
public import Proofs.SectionCut.Coordinates

/-! Uniform exponential estimates with rates that can depend on the derivative. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

def Fall (F : Solutions) :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ p, |F n p| ≤ C * exp (-a * |p.1|)

def Jets (F : Solutions) := ∀ k, Higher Fall k F

lemma reduce (ha : a ≤ b) (hC : 0 < C) (s : ℝ) :
    C * exp (-b * |s|) ≤ C * exp (-a * |s|) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg _))) hC.le

namespace Fall

lemma add (u : Fall F) (v : Fall G) : Fall (F+G) := by
  obtain ⟨a,M,ha,hM,hu⟩ := u
  obtain ⟨b,N,hb,hN,hv⟩ := v
  refine ⟨min a b,M+N,lt_min ha hb,add_pos hM hN,?_⟩
  filter_upwards [hu,hv] with n h k p
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h p).trans (reduce (min_le_left ..) hM _))
    ((k p).trans (reduce (min_le_right ..) hN _)))

lemma neg (u : Fall F) : Fall (-F) := by
  simpa only [Fall,Pi.neg_apply,abs_neg]

lemma sub (u : Fall F) (v : Fall G) : Fall (F-G) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

lemma mul (u : Fall F) (v : Bound 0 G) : Fall (G*F) := by
  obtain ⟨a,M,ha,hM,hu⟩ := u
  obtain ⟨N,hN,hv⟩ := v
  simp only [zero_mul,exp_zero,mul_one] at hv
  refine ⟨a,N*M,ha,mul_pos hN hM,?_⟩
  filter_upwards [hu] with n h p
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul (hv _ _) (h p) (abs_nonneg _) hN.le

lemma linear (u : Fall F) (hK : 0 < K)
    (v : ∀ n p, |G n p| ≤ K * (1+|p.1|)) : Fall (G*F) := by
  obtain ⟨a,M,ha,hM,hu⟩ := u
  have hp := half_pos ha
  refine ⟨a/2,K*((1+(a/2)⁻¹)*M),hp,by positivity,?_⟩
  filter_upwards [hu] with n h p
  have h₁ : 1 ≤ exp (a/2*|p.1|) := one_le_exp (by positivity)
  have h₂ : |p.1| ≤ (a/2)⁻¹ * exp (a/2*|p.1|) := by
    rw [le_inv_mul_iff₀ hp]
    exact (lt_add_one _).le.trans (add_one_le_exp _)
  have h₃ : 1+|p.1| ≤ (1+(a/2)⁻¹)*exp (a/2*|p.1|) := by
    rw [add_mul,one_mul]
    exact add_le_add h₁ h₂
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  apply (mul_le_mul ((v n p).trans (mul_le_mul_of_nonneg_left h₃ hK.le)) (h p)
    (abs_nonneg _) (by positivity)).trans_eq
  rw [show -(a/2)*|p.1| = a/2*|p.1| + -a*|p.1| by ring,exp_add]
  ring

end Fall

namespace Jets

lemma base (u : Jets F) : Fall F := (u 0).2
lemma x (u : Jets F) : Jets (fun n => dx (F n)) := fun k => (u (k+1)).2.1
lemma tangent (u : Jets F) : Jets (fun n => dy (F n)) := fun k => (u (k+1)).2.2

lemma sub (u : Jets F) (v : Jets G) : Jets (F-G) :=
  fun k => Higher.sub Fall.sub (u k) (v k)

lemma mul (u : Jets F) (v : SectionBlend.Control 0 G) : Jets (G*F) :=
  fun k => Higher.mul Fall.add (fun hv hu => hu.mul hv) (v k) (u k)

end Jets

end Tangential.ModeBounds
