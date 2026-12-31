module
public import Proofs.LiftGap.Coercive

/-! From the prescribed moving-window estimate to integrability with a strictly faster exponential weight. -/
@[expose] public noncomputable section
namespace Tangential.GrowthWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE GrowingFlux Transverse LiftGap

def Growth (ν : ℝ) (m : Line) := ∃ C > 0, ∀ t, GrowingODE.cost m t ≤ (C*exp (ν*|t|))^2

variable {m f p : Line} {ν d : ℝ}

lemma spread (hf : Continuous f) (hi : Integrable (fun t => ∫ z in GrowingODE.window t, |f z|)) :
    Integrable f := by
  let S := {x : Pt | x.1 - 1 ≤ x.2 ∧ x.2 ≤ x.1 + 1}
  have hs : MeasurableSet S := (measurableSet_le (measurable_fst.sub measurable_const)
    measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  let G := S.indicator (fun x => f x.2)
  have he (t : ℝ) : (fun z => G (t,z)) = (GrowingODE.window t).indicator f := by
    ext z
    by_cases h : z ∈ GrowingODE.window t
    · exact (indicator_of_mem (show (t,z) ∈ S from h) _).trans (indicator_of_mem h _).symm
    exact (indicator_of_notMem (show (t,z) ∉ S from h) _).trans (indicator_of_notMem h _).symm
  have hm : AEStronglyMeasurable G volume :=
    (hf.comp continuous_snd).aestronglyMeasurable.indicator hs
  have hh : Integrable G volume := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun t => ?_,?_⟩
    · rw [he]
      exact hf.integrableOn_Icc.integrable_indicator measurableSet_Icc
    refine hi.congr (Eventually.of_forall fun t => ?_)
    change (∫ z in GrowingODE.window t, |f z|) = ∫ z, ‖G (t,z)‖
    rw [← integral_indicator (show MeasurableSet (GrowingODE.window t) from measurableSet_Icc)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change _ = ‖(fun y => G (t,y)) z‖
    rw [he,Real.norm_eq_abs]
    by_cases h : z ∈ GrowingODE.window t <;> simp [h]
  refine (hh.integral_prod_right.const_mul (1/2:ℝ)).congr (Eventually.of_forall fun z => ?_)
  have hz : (fun t => G (t,z)) = (Icc (z-1) (z+1)).indicator (fun _ => f z) := by
    ext t
    have ha : (t,z) ∈ S ↔ t ∈ Icc (z-1) (z+1) := by
      simp only [S,mem_ofPred_eq,mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    simp only [G,indicator,ha]
  change 1/2 * (∫ t, G (t,z)) = f z
  rw [hz,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    show z+1-(z-1) = 2 by ring,max_eq_left (by norm_num),smul_eq_mul]
  ring

lemma exp_mass (hm : Continuous m) (hg : Growth ν m) (hd : 0 < d) (hν : ν < d) :
    Integrable (fun z => (exp (-d*|z|)*m z)^2) := by
  obtain ⟨C,hC,hb⟩ := hg
  let f : Line := fun z => (exp (-d*|z|)*m z)^2
  have hf : Continuous f := ((Real.continuous_exp.comp (continuous_const.mul continuous_id'.abs)).mul hm).pow 2
  refine spread hf ?_
  have hi := (exp_abs_int (show 0 < 2*(d-ν) by linarith)).const_mul (C^2*exp (2*d))
  have he (t : ℝ) : (∫ z in GrowingODE.window t, |f z|) =
      (∫ z in (0:ℝ)..t+1, |f z|) - ∫ z in (0:ℝ)..t-1, |f z| := by
    rw [intervalIntegral.integral_interval_sub_left (hf.abs.intervalIntegrable _ _)
      (hf.abs.intervalIntegrable _ _),intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have ha : Continuous (fun t => ∫ z in GrowingODE.window t, |f z|) := by
    simp_rw [he]
    have hk := intervalIntegral.continuous_primitive (fun x y => hf.abs.intervalIntegrable (μ:=volume) x y) 0
    exact (hk.comp (continuous_id'.add continuous_const)).sub (hk.comp (continuous_id'.sub continuous_const))
  refine hi.mono' ha.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hh : (∫ z in GrowingODE.window t, |f z|) ≤
      ∫ z in GrowingODE.window t, exp (d-d*|t|)^2 * m z^2 := by
    refine setIntegral_mono_on hf.abs.integrableOn_Icc ((hm.pow 2).integrableOn_Icc.const_mul _)
      measurableSet_Icc fun z hz => ?_
    have ht : |t-z| ≤ 1 := abs_le.mpr ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    change |(exp (-d*|z|)*m z)^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _),mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (exp_pos _).le _ 2
    exact exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub t z).trans ht) hd.le])
  rw [integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (hb t) (sq_nonneg _)).trans (le_of_eq ?_))
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  conv_lhs => rw [mul_left_comm,← exp_add]
  rw [mul_assoc (C^2),← exp_add]
  push_cast
  ring_nf

end Tangential.GrowthWeight

