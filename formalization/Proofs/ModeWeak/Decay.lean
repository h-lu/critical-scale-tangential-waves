module
public import Proofs.ModeWeak.Equation
public import Proofs.MovingTest.Weighted

/-! From exponential decay on each strip to the frozen local form domain. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

def Capped (a : ℝ) (f : Field) := ∀ T : ℝ, ∃ C > 0, ∀ x : Pt, |x.2| ≤ T →
  |f x| ≤ C*exp (-a*|x.1|)

lemma cut_cap (ha : 0 < a) (hr : Good R) (hq : Continuous q) :
    Capped a (transverse q * R) := by
  intro T
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨C,hC,h⟩ := hr.local_bound ha (isCompact_Icc (a:=-T) (b:=T))
  refine ⟨(|B|+1)*C,by positivity,fun x hx => ?_⟩
  have ht : x.2 ∈ Icc (-T) T := abs_le.mp hx
  have hb : |q x.2| ≤ |B|+1 := by
    rw [← Real.norm_eq_abs]
    exact ((hB _ ht).trans (le_abs_self _)).trans (lt_add_one _).le
  rw [Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul hb (h _ _ ht) (abs_nonneg _) (by positivity)

namespace Capped

lemma add (hf : Capped a f) (hr : Capped a r) : Capped a (f+r) := by
  intro T
  obtain ⟨C,hC,he⟩ := hf T
  obtain ⟨B,hB,hb⟩ := hr T
  refine ⟨C+B,add_pos hC hB,fun p hp => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le ..).trans (add_le_add (he _ hp) (hb _ hp))

lemma sub (hf : Capped a f) (hr : Capped a r) : Capped a (f-r) := by
  rw [sub_eq_add_neg]
  apply hf.add
  simpa only [Capped,Pi.neg_apply,abs_neg] using hr

lemma integrable (hf : Capped a f) (ha : 0 < a) (hc : Continuous f) (T : ℝ) :
    IntegrableOn f (band T) := by
  obtain ⟨C,hC,he⟩ := hf T
  have hi : IntegrableOn (fun p : Pt => exp (-a*|p.1|)*C) (band T) := by
    unfold IntegrableOn
    rw [band_prod]
    exact (exp_abs_int ha).mul_prod (integrableOn_const (by simp))
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (band T) from
    measurableSet_lt continuous_snd.abs.measurable measurable_const)] with p hp
  rw [Real.norm_eq_abs,mul_comm]
  exact he p (le_of_lt hp)

lemma square (hf : Capped a f) (ha : 0 < a) : Capped a (fun p => f p ^ 2) := by
  intro T
  obtain ⟨C,hC,he⟩ := hf T
  refine ⟨C*C,by positivity,fun p hp => ?_⟩
  have hu := he p hp
  have ht := hu.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))))
  dsimp only
  rw [sq,abs_mul,mul_assoc]
  exact mul_le_mul ht hu (abs_nonneg _) hC.le

lemma l2 (hf : Capped a f) (ha : 0 < a) (hc : Continuous f) : OnStrips f :=
  fun T _ => (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hf.square ha).integrable ha (hc.pow 2) T)

lemma weighted (hf : Capped a f) (ha : 0 < a) :
    Capped a (fun p => |p.1| * f p ^ 2) := by
  intro T
  obtain ⟨C,hC,he⟩ := hf T
  refine ⟨C/a*C,by positivity,fun p hp => ?_⟩
  have ht : |p.1| * |f p| ≤ C/a := by
    apply (mul_le_mul_of_nonneg_left (he p hp) (abs_nonneg _)).trans
    rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc]
    rw [div_le_div_iff₀ (exp_pos _) ha]
    have hh := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (a*|p.1|))) hC.le
    linarith only [hh]
  dsimp only
  rw [abs_mul,abs_abs,sq,abs_mul,← mul_assoc,mul_assoc (C/a)]
  exact mul_le_mul ht (he p hp) (abs_nonneg _) (by positivity)

end Capped

end Tangential.ModeWeak
