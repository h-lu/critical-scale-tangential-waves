module
public import Proofs.CylColumns.Phase

/-! Integrable estimates on a variable length slab with no hidden dependence on its period. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f k : Field} {C D T : ℝ}

def envelope (s : ℝ) := exp (-1 * |s|)
def volumeFactor := (∫ s, envelope s) + 1
def Bound (C : ℝ) (f : Field) := ∀ x, |f x| ≤ C * envelope x.1

lemma env_int : Integrable envelope := exp_abs_int one_pos
lemma env_small (s : ℝ) : envelope s ≤ 1 := exp_le_one_iff.mpr (by simp)
lemma env_pos (s : ℝ) : 0 < envelope s := exp_pos _
lemma factor_pos : 0 < volumeFactor :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun s => (env_pos s).le) one_pos

lemma env_slab (C T : ℝ) :
    IntegrableOn (fun x : Pt => C * envelope x.1) (region (some T)) := by
  rw [IntegrableOn,measure_region]
  have hi : IntegrableOn (fun _ : ℝ => C) (spanZ (some T)) :=
    integrableOn_const (by simp [spanZ])
  exact (env_int.mul_prod hi).congr (Eventually.of_forall fun x => mul_comm _ _)

lemma env_mass (ht : 0 < T) (hc : 0 ≤ C) :
    (∫ x in region (some T), C * envelope x.1) ≤ C * volumeFactor * T := by
  rw [measure_region]
  have he := integral_prod_mul (μ:=volume) (ν:=volume.restrict (spanZ (some T)))
    envelope (fun _ => C)
  simp only [spanZ,setIntegral_const,Measure.real,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal ht.le,smul_eq_mul] at he
  simp_rw [mul_comm C (envelope _)]
  rw [spanZ,he,volumeFactor]
  linarith only [mul_nonneg hc ht.le]

namespace Bound

lemma pos (hf : Bound C f) : 0 ≤ C := by
  simpa [envelope] using (abs_nonneg _).trans (hf 0)

lemma sup (hf : Bound C f) (x : Pt) : |f x| ≤ C :=
  (hf _).trans (mul_le_of_le_one_right hf.pos (env_small _))

lemma mono (hf : Bound C f) (hh : C ≤ D) : Bound D f :=
  fun x => (hf x).trans (mul_le_mul_of_nonneg_right hh (env_pos _).le)

lemma add (hf : Bound C f) (hg : Bound D k) : Bound (C+D) (f+k) := by
  intro x
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf x) (hg x))

lemma sub (hf : Bound C f) (hg : Bound D k) : Bound (C+D) (f-k) := by
  intro x
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub ..).trans (add_le_add (hf x) (hg x))

lemma left (hf : Bound C f) (hg : ∀ x, |k x| ≤ D) : Bound (D*C) (k*f) := by
  intro x
  rw [Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul (hg _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hg x))

lemma right (hf : Bound C f) (hg : ∀ x, |k x| ≤ D) : Bound (C*D) (f*k) :=
  by rw [mul_comm C,mul_comm f]; exact hf.left hg

lemma sq (hf : Bound C f) : Bound (C^2) (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact hf.right hf.sup

lemma slice (hf : Bound C f) (hc : Continuous f) (t : ℝ) :
    Integrable (fun s => f (s,t)) := by
  refine (env_int.const_mul C).mono'
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (hf (s,t))

lemma integrable (hf : Bound C f) (hc : Continuous f) (T : ℝ) :
    IntegrableOn f (region (some T)) := by
  refine (env_slab C T).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x)

lemma l2 (hf : Bound C f) (hc : Continuous f) (T : ℝ) : L2Cell (some T) f :=
  (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (hf.sq.integrable (hc.pow 2) T)

lemma integral (hf : Bound C f) (ht : 0 < T) :
    |∫ x in region (some T), f x| ≤ C * volumeFactor * T := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (env_slab C T) ?_).trans (env_mass ht hf.pos)
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x)

lemma square (hf : Bound C f) (ht : 0 < T) :
    sqMass (region (some T)) f ≤ C ^ 2 * volumeFactor * T :=
  (le_abs_self _).trans (hf.sq.integral ht)

end Bound

end Tangential.CylSize
