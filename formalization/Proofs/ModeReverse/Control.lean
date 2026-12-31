module
public import Proofs.ModeReverse.Form
public import Proofs.Ends.Band

/-! A pointwise normal exponential tail controls the precise unit-window norm in Growing. -/
@[expose] public noncomputable section
namespace Tangential.ModeReverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data ModeWeak ModeWeight

variable {c : Cells} {f u r R W φ : Field} {a η : ℝ} {σ : Line}

open GrowingWeak GrowingODE

variable {w : Line} {B K : ℝ}

lemma tail (ha : 0 < a) (B : ℝ) : MemLp (fun s : ℝ => exp (B-a*|s|)) 2 := by
  apply (memLp_two_iff_integrable_sq (show Continuous (fun s : ℝ => exp (B-a*|s|))
    by fun_prop).aestronglyMeasurable).mpr
  have hi := (exp_abs_int (add_pos ha ha)).const_mul (exp (B+B))
  exact hi.congr (Eventually.of_forall fun s => by
    dsimp only
    rw [← exp_add,sq,← exp_add]; congr 1; ring)

lemma control (ha : 0 < a) (hf : OnStrips f)
    (hw : ∀ s t, |s-t| < 1 → w s ≤ w t + K)
    (hb : ∀ p, |f p| ≤ exp (w p.2 + (B-a*|p.1|))) :
    Controlled f w := by
  let q := fun s : ℝ => exp ((B+K)-a*|s|)
  have hq : MemLp q 2 := tail ha _
  let C := 2*(∫ x, q x ^ 2)
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨√C+1,by positivity,fun t => ?_⟩
  have hs : Ends.band univ t 1 ⊆ GrowingWeak.band (|t|+1) := by
    intro p hp
    change |p.2| < _
    linarith only [hp.2,abs_sub_abs_le_abs_sub p.2 t]
  have hu := (hf _ (by positivity : 0 < |t|+1)).mono_measure (Measure.restrict_mono hs le_rfl)
  have hq' : MemLp (fun s => exp (w t)*q s) 2 := hq.const_mul _
  have hi := Ends.band_bound MeasurableSet.univ one_pos hq' hu (fun p hp => by
    apply (hb p).trans
    unfold q
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hw _ _ hp.2]))
  have he : Ends.band univ t 1 = slabAt t := by ext; simp [Ends.band,slabAt]
  rw [he,div_one] at hi
  simp only [mul_pow,integral_const_mul] at hi
  apply le_trans (b:=√C * exp (w t)) _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (exp_pos _).le)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hc]
  exact hi.trans_eq (by unfold C; ring)

lemma absolute (ha : 0 < a) (hf : OnStrips f) (hη : 0 ≤ η)
    (hb : ∀ p, |f p| ≤ exp (η*|p.2| + (B-a*|p.1|))) :
    Controlled f (fun t => η*|t|) := by
  refine control (K:=η) ha hf (fun s t h => ?_) hb
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub s t]) hη

lemma forward (ha : 0 < a) (hf : OnStrips f) (hη : 0 ≤ η)
    (hb : ∀ p, |f p| ≤ exp (η*p.2 + (B-a*|p.1|))) :
    Controlled f (fun t => η*t) := by
  refine control (K:=η) ha hf (fun s t h => ?_) hb
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h).2]) hη

end Tangential.ModeReverse
