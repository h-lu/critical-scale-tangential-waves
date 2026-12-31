module
public import Proofs.CylReturn.Projection
public import Proofs.PeriodicWeak.Smooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A bounded right inverse for longitudinal differentiation on tests of mean zero. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


def avg (T : ℝ) (q : Line) := ∫ x in Ico 0 T, q x
def size (T : ℝ) (q : Line) := ∫ x in Ico 0 T, |q x|

lemma size_nonneg (T : ℝ) (q : Line) : 0 ≤ size T q := integral_nonneg fun _ => abs_nonneg _
lemma avg_le (T : ℝ) (q : Line) : |avg T q| ≤ size T q := by
  simpa only [avg,size,Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ:=volume.restrict (Ico 0 T)) q
lemma avg_one (ht : 0 < T) : avg T 1 = T := by
  simp [avg,Measure.real,Real.volume_Ico,ht.le]
lemma size_one (ht : 0 < T) : size T 1 = T := by
  simp [size,Measure.real,Real.volume_Ico,ht.le]
lemma size_le (ht : 0 < T) (hb : ∀ t, |q t| ≤ B) : size T q ≤ T*B := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
    (integrableOn_const (s:=Ico 0 T) (C:=B) (by simp)) (Eventually.of_forall hb)).trans ?_
  simp [Measure.real,Real.volume_Ico,ht.le]

namespace Cycle

lemma int (hq : Cycle T q) : IntegrableOn q (Ico 0 T) :=
  hq.reg.continuous.integrableOn_Icc.mono_set Ico_subset_Icc_self

lemma sub_size (hq : Cycle T q) (hp : Cycle T p) (a : ℝ) :
    size T (q-a • p) ≤ size T q + |a| * size T p := by
  rw [size,size,size,← integral_const_mul,← integral_add hq.int.abs (hp.int.abs.const_mul _)]
  apply integral_mono (hq.sub (hp.scale a)).int.abs (hq.int.abs.add (hp.int.abs.const_mul _))
  intro x
  simpa [abs_mul] using abs_sub (q x) (a*p x)

lemma primitive (ht : 0 < T) (hq : Cycle T q) (hz : avg T q = 0) :
    ∃ k, Cycle T k ∧ deriv k = q ∧ ∀ t, |k t| ≤ size T q := by
  have hd : deriv (PeriodicWeak.prim q) = q :=
    funext fun x => (PeriodicWeak.der_prim hq.reg.continuous x).deriv
  have hs : ContDiff ℝ ∞ (PeriodicWeak.prim q) := by
    rw [contDiff_infty]
    exact fun n => PeriodicWeak.primitive_c (hq.reg.of_le (by simp))
  have hp : Function.Periodic (PeriodicWeak.prim q) T := by
    intro t
    rw [PeriodicWeak.prim,hq.per.intervalIntegral_add_eq_add 0 t
      hq.reg.continuous.intervalIntegrable,zero_add,intervalIntegral.integral_of_le ht.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc,show (∫ x in Ico (0:ℝ) T, q x) = 0 from hz,add_zero]
    rfl
  refine ⟨_,⟨hs,hp⟩,hd,fun t => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht t 0
  rw [zero_add] at hn
  rw [← hp.sub_zsmul_eq n,PeriodicWeak.prim,intervalIntegral.integral_of_le hn.1,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  refine (avg_le _ _).trans ?_
  exact setIntegral_mono_set hq.int.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h => Ico_subset_Ico_right hn.2.le h)

lemma corrected (ht : 0 < T) (hq : Cycle T q) (hp : Cycle T p)
    (ha : size T p = |avg T p|) (hn : avg T p ≠ 0) :
    ∃ k, Cycle T k ∧ deriv k = q-(avg T q/avg T p) • p ∧ ∀ t, |k t| ≤ 2*size T q := by
  let a := avg T q/avg T p
  have hz : avg T (q-a • p) = 0 := by
    rw [avg,integral_sub' hq.int (hp.int.smul a)]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  obtain ⟨k,hk,he,hb⟩ := primitive ht (hq.sub (hp.scale a)) hz
  refine ⟨_,hk,he,fun t => (hb t).trans ((sub_size hq hp a).trans ?_)⟩
  rw [ha,← abs_mul,show a * avg T p = avg T q from div_mul_cancel₀ _ hn]
  linarith only [avg_le T q]

end Cycle

end Tangential.CylReturn
