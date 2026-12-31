module
public import Proofs.TwistsFull
public import Waves.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Cartesian representatives of the phase disk, including zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

lemma act (Z : Pt) : 0 ≤ action Z := by
  simp only [action,dot2,← sq]
  positivity

lemma act_eq (hj : 0 ≤ j) (α : ℝ) : action (polar j α) = j := by
  simp only [action,dot2,polar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← sq,mul_pow,
    sq_sqrt (mul_nonneg zero_le_two hj)]
  rw [← mul_add,cos_sq_add_sin_sq]
  ring

open Switching.Low in
lemma act_analytic (Z : Pt) : AnalyticAt ℝ action Z :=
  (((analytic_fst Z).mul (analytic_fst Z)).add
    ((analytic_snd Z).mul (analytic_snd Z))).div_const

lemma act_zero : action 0 = 0 := by simp [action,dot2]

lemma origin : action Z = 0 ↔ Z = 0 := by
  constructor
  · intro h
    simp only [action,dot2,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at h
    exact Prod.ext (by change Z.1 = 0; nlinarith [sq_nonneg Z.2])
      (by change Z.2 = 0; nlinarith [sq_nonneg Z.1])
  rintro rfl
  exact act_zero

def angle (Z : Pt) := Complex.arg ⟨Z.1,Z.2⟩

lemma represent (Z : Pt) : polar (action Z) (angle Z) = Z := by
  let z : ℂ := ⟨Z.1,Z.2⟩
  have h : √(2*action Z) = ‖z‖ := by
    rw [action,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),show dot2 Z Z = Complex.normSq z from (Complex.normSq_apply z).symm,Complex.normSq_eq_norm_sq,sqrt_sq (norm_nonneg _)]
  rw [polar,h]
  exact Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

lemma unique (hj : 0 < j) (h : polar j α = polar j θ) : SameAngle tau α θ := by
  have hp := (sqrt_pos.mpr (mul_pos two_pos hj)).ne'
  have h₁ : cos α = cos θ := mul_left_cancel₀ hp (congrArg Prod.fst h)
  have h₂ : sin α = sin θ := mul_left_cancel₀ hp (congrArg Prod.snd h)
  have he : cos (α-θ) = 1 := by rw [cos_sub,h₁,h₂,← sq,← sq,cos_sq_add_sin_sq]
  exact ((cos_eq_one_iff _).mp he).imp (fun _ h => h.symm)

lemma shift_period {f : Field} (h : Period f tau) (he : SameAngle tau α θ) :
    shift f α = shift f θ := by
  obtain ⟨i,hi⟩ := he
  rw [sub_eq_iff_eq_add.mp hi]
  funext ⟨s,z⟩
  simp only [shift,add_comm (i*tau),← add_assoc]
  exact (h.fiber s).int_mul i _

end Tangential.PhaseDisk
