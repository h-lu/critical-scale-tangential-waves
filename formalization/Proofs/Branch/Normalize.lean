module
public import Proofs.Branch.Angles

/-! Recover the divided unknown from a nearby undivided solution.
The bounded inverse here tends to the identity as the field tends to
the line, even for a vanishing first coefficient. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology
variable {c : Cells} (b : Frame c c.LStar)

abbrev PairSpace (c : Cells) := ℝ × H c.LStar

def dividing (p : PairSpace c) : H c.LStar →L[ℝ] H c.LStar :=
  1 - b.response.comp (b.prod p.2 - (p.1^2-1) • b.angularOp)
def divided (p : PairSpace c) := Ring.inverse (b.dividing p) (b.tone 1)

lemma dividing_cont : Continuous b.dividing := by
  unfold dividing
  fun_prop

lemma dividing_one : b.dividing (1,0) = 1 := by simp [dividing]

lemma dividing_unit : ∀ᶠ p in 𝓝 ((1,0) : PairSpace c), IsUnit (b.dividing p) :=
  b.dividing_cont.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (b.dividing (1,0)) by rw [b.dividing_one]; exact isUnit_one))

lemma divided_limit : Tendsto b.divided (𝓝 ((1,0) : PairSpace c)) (𝓝 (b.tone 1)) := by
  have hh : ContinuousAt Ring.inverse (b.dividing (1,0)) := by
    rw [b.dividing_one]
    exact NormedRing.inverse_continuousAt 1
  have he : ContinuousAt b.divided ((1,0) : PairSpace c) :=
    (hh.comp b.dividing_cont.continuousAt).clm_apply continuousAt_const
  have hz : b.divided (1,0) = b.tone 1 := by simp [divided,b.dividing_one]
  simpa only [hz] using he.tendsto

lemma no_sine {y : H c.LStar} (he : b.act .reverse (b.linePoint+y) = b.linePoint+y) :
    b.phaseCoeff (-1) y = 0 := by
  rw [map_add,b.act_linePoint,add_right_inj] at he
  exact even_mode_zero (y:=b.R y) (by rw [← b.act_R,he])

lemma divide_solution {p : PairSpace c}
    (hu : IsUnit (b.dividing p))
    (he : b.act .reverse (b.linePoint+p.2) = b.linePoint+p.2)
    (hh : b.equationMap p.1 (b.linePoint+p.2) = 0) :
    p.2 = b.phaseCoeff 1 p.2 • b.divided p := by
  have h := b.expand_equation p.2 p.1 1
  rw [one_smul,one_smul,one_smul,hh,eq_comm,sub_eq_zero,← eq_sub_iff_add_eq] at h
  have hw : b.dividing p p.2 = b.phaseCoeff 1 p.2 • b.tone 1 := by
    rw [dividing,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,sub_apply,smul_apply]
    rw [← h,b.response_J,b.no_sine he,zero_smul,add_zero,sub_sub_cancel]
  have hz := DFunLike.congr_fun (Ring.inverse_mul_cancel (b.dividing p) hu) p.2
  rw [mul_apply_eq_comp,one_apply_eq_self] at hz
  rw [hw,map_smul] at hz
  exact hz.symm

lemma divide_chart {y : H c.LStar} {a r : ℝ} (ha : a ≠ 0)
    (ht : b.phaseCoeff 1 (a • y) = a) (hs : b.phaseCoeff (-1) (a • y) = 0)
    (hh : b.equationMap r (b.linePoint+a • y) = 0) :
    b.chartEq (a,y) = 0 ∧ r^2 = 1+a*b.tune y := by
  have h₁ : b.phaseCoeff 1 y = 1 := by
    rw [map_smul,smul_eq_mul] at ht
    exact mul_left_cancel₀ ha (ht.trans (mul_one _).symm)
  have h₂ : b.phaseCoeff (-1) y = 0 := by
    rw [map_smul,smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left ha
  rw [b.expand_equation,smul_eq_zero] at hh
  have h := hh.resolve_left ha
  have h' := congrArg (b.modeFunc 1) h
  rw [map_sub,map_add,map_smul,map_smul,b.mode_K (Or.inl rfl),h₁,b.mode_J (Or.inl rfl),
    smul_eq_mul,smul_eq_mul,mul_one,zero_add,map_zero] at h'
  have hr : r^2-1 = a*b.tune y := by
    rw [tune,← mul_div_assoc,eq_div_iff b.lines.a_pos.ne']
    exact sub_eq_zero.mp h'
  have hj : b.J b.linePoint y = a • b.forcing y := by
    rw [hr,sub_eq_zero] at h
    rw [forcing,smul_sub,smul_smul]
    exact eq_sub_of_add_eq h
  have hx := congrArg b.response hj
  rw [b.response_J,h₁,h₂,one_smul,zero_smul,add_zero,map_smul] at hx
  exact ⟨(b.chart_iff ..).mpr (sub_eq_iff_eq_add'.mp hx),by linarith only [hr]⟩

end Tangential.Galerkin.Frame
