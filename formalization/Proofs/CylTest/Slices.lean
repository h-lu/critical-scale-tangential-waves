module
public import Proofs.CylTest.Periodize

/-! Transverse integrals of exponentially localized periodic integrands. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}


def cut (f : Field) (y : ℝ) := ∫ s, f (s,y)

lemma cut_bound (hb : Bound C f) (y : ℝ) :
    |cut f y| ≤ C * ∫ s, envelope s := by
  rw [← integral_const_mul,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (env_int.const_mul C) (Eventually.of_forall fun s =>
    (Real.norm_eq_abs _).trans_le (hb (s,y)))

lemma cut_cont (hf : Continuous f) (hb : Bound C f) : Continuous (cut f) := by
  have hm (z : ℝ) : AEStronglyMeasurable (fun s => f (s,z)) volume :=
    (hf.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
  exact continuous_of_dominated hm (fun y => Eventually.of_forall fun s =>
    (Real.norm_eq_abs _).trans_le (hb (s,y))) (env_int.const_mul C)
    (Eventually.of_forall fun _ => hf.comp (continuous_const.prodMk continuous_id'))

lemma datum (hf : Smooth T f) (hb : Bound C f) : PeriodicWeak.Datum T (cut f) := by
  refine ⟨fun y => ?_,(cut_cont hf.reg.continuous hb).integrableOn_Icc.mono_set Ico_subset_Icc_self⟩
  exact congrArg (fun k : Line => ∫ s, k s) (funext fun s => congrFun hf.per (s,y))

lemma strip_int (ht : 0 < T) (hf : Continuous f) (hb : Bound C f) (hφ : CylReturn.Cycle T φ) :
    (∫ x in region (some T), (transverse φ*f) x) = ∫ y in Ico 0 T, φ y*cut f y := by
  obtain ⟨D,hD⟩ := hφ.bound ht
  have hk : Bound (D*C) (transverse φ*f) := hb.left fun x => hD x.2
  have hi := hk.integrable (hφ.smooth.reg.continuous.mul hf) T
  unfold IntegrableOn at hi
  rw [measure_region] at hi ⊢
  rw [integral_prod_symm _ hi,spanZ,setIntegral_congr_set Ioo_ae_eq_Ico]
  simp only [transverse,Pi.mul_apply,integral_const_mul,cut]

lemma lift (ht : 0 < T) (hf : Smooth T f) (hb : Bound C f) (hφ : compactLine φ) (t : ℝ) :
    (∫ x in region (some T), (transverse (roll T t φ)*f) x) =
      ∫ y, φ y*cut f (y+t) := by
  rw [strip_int ht hf.reg.continuous hb (roll_cycle ht hφ t),roll_int ht (datum hf hb) hφ t]

lemma average_le (ht : 0 < T) (hf : Continuous f) (hb : Bound C f)
    (hh : ∀ y, cut f y ≤ a) (t : ℝ) :
    (∫ x in region (some T), (transverse (roll T t pulse)*f) x) ≤ a := by
  have hc := (roll_cycle ht pulse_test.1 t).reg.continuous
  rw [strip_int ht hf hb (roll_cycle ht pulse_test.1 t)]
  refine le_trans (b:=(∫ y in Ico 0 T, roll T t pulse y*a))
    (integral_mono ((hc.mul (cut_cont hf hb)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      ((hc.mul continuous_const).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (fun y => mul_le_mul_of_nonneg_left (hh y) (nonneg T t y))) ?_
  rw [integral_mul_const,show (∫ y in Ico 0 T, roll T t pulse y) = 1 from normalized ht t,
    one_mul]

end Tangential.CylTest
