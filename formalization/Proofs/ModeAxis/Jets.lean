module
public import Proofs.ModeIntegral.Ambient

/-! Transfer of derivative-dependent decay through tangential translations and fixed cell dilations. -/
@[expose] public noncomputable section
namespace Tangential.ModeAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact ModeScale ModeIntegral
open Wall.Blowup Rates SmoothLimit
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

def rescale (F : Solutions) (T : Steps) (ρ k : ℝ) : Solutions :=
  fun n => k • dilate (shift (F n) (T n)) ρ⁻¹

lemma fall (e : Fall F) (hρ : 0 < ρ) (T : Steps) (k : ℝ) :
    Fall (rescale F T ρ k) := by
  obtain ⟨a,M,ha,hM,he⟩ := e
  refine ⟨a*ρ⁻¹,(|k|+1)*M,by positivity,by positivity,?_⟩
  filter_upwards [he] with n hn p
  rw [rescale,Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  apply mul_le_mul (lt_add_one _).le _ (abs_nonneg _) (by positivity)
  apply (hn (ρ⁻¹*p.1,ρ⁻¹*p.2+T n)).trans_eq
  simp only [abs_mul,abs_of_pos (inv_pos.mpr hρ),neg_mul,mul_assoc]

lemma higher (e : Higher Fall m F) (hρ : 0 < ρ) (T : Steps) (k : ℝ) :
    Higher Fall m (rescale F T ρ k) := by
  induction m generalizing F k with
  | zero =>
    exact ⟨fun n => (smooth_dilate (smooth_shift (e.1 n) _) _).const_smul k,fall e.2 hρ T k⟩
  | succ m ih =>
    refine ⟨ih e.1 k,?_,?_⟩
    · simp only [rescale,dx_smul,dx_dilate ((smooth_shift (e.base.1 _) _).differentiable (by simp)),
        dx_shift,smul_smul]
      exact ih e.2.1 (k*ρ⁻¹)
    simp only [rescale,dy_smul,dy_dilate ((smooth_shift (e.base.1 _) _).differentiable (by simp)),
      dy_shift (e.diff _),smul_smul]
    exact ih e.2.2 (k*ρ⁻¹)

lemma rewrite_pull (hh : ∀ n, 0 < H n) (Y : Steps) (F : Solutions) (ρ k : ℝ) :
    (fun n => k • ModeScale.pull ρ (H n) (Y n) (F n)) =
      rescale (fun n => fast (H n) (F n)) (fun n => Y n/H n) ρ k := by
  funext n p
  simp only [rescale,ModeScale.pull,dilate,shift,fast,slide,Function.comp_apply,point,
    ModeChart.pair,Pi.smul_apply,mul_add,mul_div_cancel₀ _ (hh n).ne',add_comm (Y n)]

lemma scaled (hh : ∀ n, 0 < H n) (hρ : 0 < ρ) (Y : Steps)
    (e : Jets (fun n => fast (H n) (F n))) (k : ℝ) :
    Jets (fun n => k • ModeScale.pull ρ (H n) (Y n) (F n)) := by
  rw [rewrite_pull hh]
  exact fun m => higher (e m) hρ _ _

lemma bounded (e : Jets F) : SmoothLimit.Bounded F := by
  intro k
  refine (e k).map fun G h K _ => ?_
  obtain ⟨a,M,ha,hM,he⟩ := h
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with n hn p _
  exact (hn p).trans (mul_le_of_le_one_right hM.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))))

end Tangential.ModeAxis
