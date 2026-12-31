module
public import Proofs.Spectral.Panel
public import Proofs.Spectral.Tests.W24
public import Proofs.Spectral.Tests.W25

/-! The endpoint comparison profile is constant in angle. The
first test has zero correction, the second excludes one functional. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate PeriodLaw Set

def X₀ : Line := fun s => seed (center ng nl) (s,0)

theorem normal_trace : TraceZero 51 [nl] := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  intro x hx
  rw [nl,List.mem_singleton] at hx
  subst x
  decide +kernel

theorem normal_size : tableWeight 51 unit 0 nl ≤ 3400000000000000000 := by decide +kernel

lemma normal_center (p : Pt) : |center ng nl p| ≤ 34/10 := by
  have h : |eval 51 nl unit p| ≤ (3400000000000000000:ℝ) :=
    (eval_bound ..).trans (by exact_mod_cast normal_size)
  rw [center,abs_div,D_cast,abs_of_pos (show (0:ℝ)<10^18 by norm_num),div_le_iff₀ (by positivity)]
  exact h.trans (by norm_num)

lemma normal_modes : CutModes (center ng nl)
    (predict 51 1 [nl] normal 1) (predict 51 1 [nl] angle 1) := by
  rw [show center ng nl = predict 51 1 [nl] unit 1 by
      ext; simp [center,predict,poly,ng]]
  exact ⟨predict_modes ..,predict_vanish normal_trace ..⟩

lemma normal_phys (k : ℝ) : physical k (center ng nl) = liftLine X₀ := by
  ext p
  rw [physical_apply,liftLine,X₀,seed_apply]
  simp only [center,nl,eval_one]

lemma normal_bound : Uniform univ (liftLine X₀) (34/10) := by
  intro p _
  rw [← normal_phys 1,physical_apply]
  split
  · exact normal_center _
  norm_num

lemma normal_dom {V : Line} (hv : IsUpper V) {T : ℝ} (ht : 0 < T) :
    Domain V T (liftLine X₀) := by
  rw [← normal_phys (tau/T)]
  exact normal_modes.dom hv (div_mul_cancel₀ _ ht.ne')

lemma normal_floor {a : ℝ} (ha : a ≤ 35/10) :
    Rect.floor a (Rect.profile (center ng nl)) := by
  intro p _
  rw [Rect.profile]
  linarith only [ha,Upper.lower p.1,(abs_le.mp (normal_center (p.1,Real.pi*p.2))).2]

lemma normal_shape : Shape ng nl := ⟨by decide,by decide⟩

lemma lower_test :
    Rect.Check (Finset.range 13) index 5 (-279999/100000)
      (Rect.profile (center ng nl)) w24.correct := by
  have hf : w24.freq = 5 := by
    rw [Plan.freq,show w24.lo = 5000 by rfl]
    norm_num
  have hz : w24.shift = -279999/100000 := by
    rw [Plan.shift,show w24.z = -279999 by rfl]
    norm_num
  have ht := Plan.certify (Plan.ready_direct w24.form) w24.input normal_shape
    (normal_floor (by rw [hz]; norm_num))
  rw [hf,hz] at ht
  exact ht

lemma upper_test :
    Rect.Check (Finset.range 13) index 5 (340001/100000)
      (Rect.profile (center ng nl)) w25.correct := by
  have hf : w25.freq = 5 := by
    rw [Plan.freq,show w25.lo = 5000 by rfl]
    norm_num
  have hz : w25.shift = 340001/100000 := by
    rw [Plan.shift,show w25.z = 340001 by rfl]
    norm_num
  have ht := Plan.certify (Plan.ready_direct w25.form) w25.input normal_shape
    (normal_floor (by rw [hz]; norm_num))
  rw [hf,hz] at ht
  exact ht

lemma lower_zero (f : Field) :
    Rect.constraint (Finset.range 13) index w24.correct f = 0 := by
  have hx : every (fun i => decide (w24.vec i = 0)) 13 = true := by decide +kernel
  simp only [every_spec,decide_eq_true_eq] at hx
  rw [Rect.constraint,Rect.lin]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Plan.correct,hx i (Finset.mem_range.mp hi),Int.cast_zero,zero_div,mul_zero]

end Tangential.Spectral
