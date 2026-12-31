module
public import Proofs.Interface.Geometry

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- The signed accumulated length. Periodic speed makes its increment
independent of the initial point. -/
def length (v : Line) (t : ℝ) := ∫ z in (0:ℝ)..t, v z

variable {v : Line} {T : ℝ}

@[simp] lemma length_zero (v : Line) : length v 0 = 0 := by simp [length]

lemma length_der (hv : Continuous v) (t : ℝ) : HasDerivAt (length v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable ..)
    (hv.stronglyMeasurableAtFilter ..) hv.continuousAt

lemma length_mono (hv : Continuous v) (hp : ∀ x, 0 < v x) : StrictMono (length v) :=
  strictMono_of_deriv_pos fun t => by rw [(length_der hv t).deriv];exact hp t

lemma length_positive (hv : Continuous v) (hp : ∀ x, 0 < v x) (hT : 0 < T) :
    0 < length v T := by
  simpa only [length_zero] using length_mono hv hp hT

lemma length_shift (hv : Continuous v) (hp : Function.Periodic v T) (t : ℝ) :
    length v (t+T) = length v t + length v T := by
  unfold length
  rw [← intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable 0 t)
    (hv.intervalIntegrable t (t+T)),hp.intervalIntegral_add_eq t 0,zero_add]

lemma shift_int {F : Line} {L : ℝ} (hT : 0 < T) (h : ∀ t, F (t+T) = F t + L)
    (m : ℤ) (t : ℝ) : F (t+m*T) = F t + m*L := by
  have hp : Function.Periodic (fun s => F s - (L/T)*s) T := by
    intro s
    simp only [h]
    field_simp
    ring
  have he := hp.int_mul m t
  field_simp at he
  apply mul_right_cancel₀ hT.ne'
  linarith only [he]

lemma length_onto (hv : Continuous v) (hp : ∀ x, 0 < v x)
    (hT : 0 < T) (ht : Function.Periodic v T) : Function.Surjective (length v) := by
  intro y
  have hL := length_positive hv hp hT
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hL y 0
  rw [zsmul_eq_mul,zero_add,← length_zero v] at hm
  have hc : Continuous (length v) :=
    continuous_iff_continuousAt.mpr fun t => (length_der hv t).continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hT.le hc.continuousOn (Ico_subset_Icc_self hm)
  exact ⟨z+m*T,by rw [shift_int hT (length_shift hv ht),hz,sub_add_cancel]⟩

end Tangential.Arc
