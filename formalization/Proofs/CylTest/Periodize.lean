module
public import Proofs.CylNear.Kernel
public import Proofs.PeriodicWeak.Primitive

/-! A nonnegative test of mass one based at any point of a variable circle. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}


def roll (T t : ℝ) (φ : Line) := PeriodicWeak.fold T (fun y => φ (y + -t))

lemma compact_shift (hφ : compactLine φ) (t : ℝ) : compactLine (fun y => φ (y + -t)) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const),hφ.2.comp_homeomorph (Homeomorph.addRight _)⟩

lemma roll_cycle (ht : 0 < T) (hφ : compactLine φ) (t : ℝ) : CylReturn.Cycle T (roll T t φ) :=
  ⟨PeriodicWeak.smooth ht (compact_shift hφ t).1 (compact_shift hφ t).2,PeriodicWeak.periodic _ _⟩

lemma roll_deriv (ht : 0 < T) (hφ : compactLine φ) (t : ℝ) :
    deriv (roll T t φ) = roll T t (deriv φ) := by
  rw [roll,PeriodicWeak.derivative ht (compact_shift hφ t).1 (compact_shift hφ t).2,roll]
  exact congrArg _ (funext fun x => deriv_comp_add_const φ (-t) x)

lemma roll_int {m : Line} (ht : 0 < T) (hm : PeriodicWeak.Datum T m)
    (hφ : compactLine φ) (t : ℝ) :
    (∫ y in Ico 0 T, roll T t φ y*m y) = ∫ y, φ y*m (y+t) := by
  rw [roll,hm.pair ht (compact_shift hφ t),PeriodicWeak.J,← integral_add_right_eq_self _ t]
  simp

def pulse : Line :=
  let β : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩
  β.normed volume

lemma pulse_test : compactLine pulse ∧ (∀ y, 0 ≤ pulse y) ∧ ∫ y, pulse y = 1 :=
  let β : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩
  ⟨⟨β.contDiff_normed,β.hasCompactSupport_normed⟩,β.nonneg_normed,β.integral_normed⟩

lemma nonneg (T t y : ℝ) : 0 ≤ roll T t pulse y :=
  tsum_nonneg fun _ => pulse_test.2.1 _

lemma normalized (ht : 0 < T) (t : ℝ) : avg T (roll T t pulse) = 1 := by
  have hm : PeriodicWeak.Datum T 1 :=
    ⟨fun _ => rfl,integrableOn_const (by simp)⟩
  simpa only [avg,Pi.one_apply,mul_one,pulse_test.2.2] using roll_int ht hm pulse_test.1 t

lemma unit_size (ht : 0 < T) (t : ℝ) : size T (roll T t pulse) = 1 := by
  simp only [size,abs_of_nonneg (nonneg T t _)]
  exact normalized ht t

end Tangential.CylTest
