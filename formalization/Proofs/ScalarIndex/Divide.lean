module
public import Proofs.ScalarIndex.Slope

/-! A smooth periodic quotient across every simple zero of the divisor. -/
@[expose] public noncomputable section
namespace Tangential.ScalarIndex
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {T s z : ℝ} {r : Line}


def ratio (p q : Line) : Line := fun y =>
  if q y = 0 then deriv p y / deriv q y else p y / q y

lemma local_ratio (hp : Scalar T p) (hq : Scalar T q) (hs : q s = 0) (ht : p s = 0)
    (hd : deriv q s ≠ 0) :
    ratio p q =ᶠ[𝓝 s] fun z => slope p s z / slope q s z := by
  have hh : slope q s s ≠ 0 := by rwa [center]
  filter_upwards [(slope_smooth hq s).continuous.continuousAt.eventually_ne hh] with z hz
  by_cases he : z = s
  · subst z
    rw [ratio,ite_eq_left hs,center,center]
  have h1 := factor hp s z
  have h2 := factor hq s z
  rw [ht,sub_zero] at h1
  rw [hs,sub_zero] at h2
  have hv : q z ≠ 0 := h2 ▸ mul_ne_zero (sub_ne_zero.mpr he) hz
  rw [ratio,ite_eq_right hv,← h1,← h2,mul_div_mul_left _ _ (sub_ne_zero.mpr he)]

lemma divide (hp : Scalar T p) (hq : Scalar T q) (hd : ∀ s, q s = 0 → deriv q s ≠ 0)
    (hz : ∀ s, q s = 0 → p s = 0) :
    ∃ r, Scalar T r ∧ p = q*r := by
  refine ⟨ratio p q,⟨contDiff_iff_contDiffAt.mpr (fun s => ?_),fun s => ?_⟩,funext fun s => ?_⟩
  · by_cases hs : q s = 0
    · have hh : slope q s s ≠ 0 := by rw [center]; exact hd s hs
      exact ((slope_smooth hp s).contDiffAt.div (slope_smooth hq s).contDiffAt hh).congr_of_eventuallyEq
        (local_ratio hp hq hs (hz s hs) (hd s hs))
    apply (hp.smooth.contDiffAt.div hq.smooth.contDiffAt hs).congr_of_eventuallyEq
    filter_upwards [hq.smooth.continuous.continuousAt.eventually_ne hs] with z he
    exact ite_eq_right he
  · simp only [ratio,hp.periodic s,hq.periodic s,hp.periodic.deriv s,hq.periodic.deriv s]
  · by_cases hs : q s = 0
    · rw [Pi.mul_apply,hs,zero_mul,hz s hs]
    rw [Pi.mul_apply,ratio,ite_eq_right hs,mul_div_cancel₀ _ hs]

lemma global_zeros (hT : 0 < T) (hp : Scalar T p) (hq : Scalar T q)
    (he : Turns.zeros T q ⊆ Turns.zeros T p) (s : ℝ) (hs : q s = 0) : p s = 0 := by
  obtain ⟨i,hi,_⟩ := existsUnique_add_zsmul_mem_Ico hT s 0
  rw [zero_add] at hi
  rw [← hp.periodic.zsmul i s]
  exact (he ⟨hi,(hq.periodic.zsmul i s).trans hs⟩).2

end Tangential.ScalarIndex
