module
public import Proofs.PhaseFull
public import Proofs.FrozenFull
public import Proofs.Data.Tail

/-! A confining potential rules out unbounded solutions of the homogeneous correction equation with polynomial growth. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild

variable {g : Geometry} {c : Cells} {F A : ℝ → Field} {P : Line}
  {I t y s C M R : ℝ} {u v V : Field} {x : Pt}
  
def wall := Data.plane 1 0 + Data.plane (-1) 0
lemma wall_reg : ContDiff ℝ 2 wall := (Data.plane_reg ..).add (Data.plane_reg ..)
lemma wall_pos (x : Pt) : 0 < wall x := add_pos (exp_pos _) (exp_pos _)

lemma wall_ge (x : Pt) : exp (1/2 * |x.1|)^2 ≤ wall x := by
  rw [sq,← exp_add,show 1/2 * |x.1| + 1/2 * |x.1| = |x.1| by ring]
  simp only [wall,Pi.add_apply,Data.plane,one_mul,zero_mul,add_zero,neg_one_mul]
  rcases le_total 0 x.1 with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le

lemma wall_lap (x : Pt) : lap wall x = wall x := by
  rw [wall,lap_add (Data.plane_reg ..).contDiffAt (Data.plane_reg ..).contDiffAt,
    Data.plane_lap,Data.plane_lap,Pi.add_apply]
  ring

lemma upper (hu : ContDiff ℝ 2 u) (he : ∀ x, lap u x = 2 * V x * u x)
    (hg : ∀ x, u x ≤ C * exp (1/2 * |x.1|)) (hM : 0 ≤ M)
    (hb : ∀ x, M < u x → 1 ≤ 2 * V x) (x : Pt) : u x ≤ M := by
  by_contra! hc
  let a := (u x - M) / (2 * wall x)
  have hx := wall_pos x
  have ha : 0 < a := div_pos (sub_pos.mpr hc) (by positivity)
  let m : Field := fun _ => M
  have hr : ContDiff ℝ 2 m := contDiff_const
  have hq : ContDiff ℝ 2 (a • wall) := wall_reg.const_smul a
  have hf := (hu.sub hr).sub hq
  have h : (u - m - a • wall) x ≤ 0 := by
    refine compare_nonpos isClosed_univ hf.continuous.continuousOn
      (fun _ _ => hf.contDiffAt) ⟨C^2/(4*a),?_⟩ (by simp) ?_ x trivial
    · intro z _
      rw [le_div_iff₀ (by positivity)]
      change (u z - M - a * wall z) * (4*a) ≤ _
      linarith only [sq_nonneg (2*a*exp (1/2*|z.1|)-C),
        mul_le_mul_of_nonneg_left (hg z) ha.le,mul_nonneg hM ha.le,
        mul_le_mul_of_nonneg_left (wall_ge z) (sq_nonneg a)]
    intro b hpos
    refine ⟨b,hpos,fun z _ hz => ?_⟩
    change b ≤ u z - M - a*wall z at hz
    have hp : M < u z := by linarith [mul_pos ha (wall_pos z)]
    change b ≤ lap (u - m - a • wall) z
    rw [lap_sub (f:=u-m) (hu.sub hr).contDiffAt hq.contDiffAt,lap_sub hu.contDiffAt hr.contDiffAt,
      lap_smul,Pi.smul_apply,smul_eq_mul,wall_lap,he,show lap m z = 0 by simp [m,lap,dx,dy]]
    linarith [mul_le_mul_of_nonneg_right (hb z hp) (hM.trans hp.le)]
  have h₁ : a * (2 * wall x) = u x - M := div_mul_cancel₀ _ (by positivity)
  change u x - M - a * wall x ≤ 0 at h
  linarith

end Tangential.PhaseLower
