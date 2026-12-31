module
public import Proofs.Data.Gap

/-! Reduction of the odd part to a zero-axis solution in the original
coordinates. The growth threshold is independent of both background fields. -/
public noncomputable section
namespace Tangential
open Set Rates Data
open scoped ContDiff
variable {r a ν d : ℝ} {n : ℕ} {D F w u : Field} {c : Cells}

lemma Rates.Tilted.dilate (h : Tilted ν (fun _ : Unit => D)) (a : ℝ) (hr : 0 < r) :
    Tilted (ν*r) (fun _ : Unit => a • Tangential.dilate D r) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := h (b/r) (by positivity)
  refine ⟨(|a|+1)*C,by positivity,fun i x => ?_⟩
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  have he := h i (r*x.1,r*x.2)
  dsimp only at he
  rw [abs_mul,abs_mul,abs_of_pos hr,show -(b/r)*(r*|x.1|) = -b*|x.1| by field_simp,
    ← mul_assoc ν] at he
  exact mul_le_mul (lt_add_one _).le he (abs_nonneg _) (by positivity)

lemma Rates.Higher.dilate_tilted (h : Higher (Tilted ν) n (fun _ : Unit => D))
    (a : ℝ) (hr : 0 < r) :
    Higher (Tilted (ν*r)) n (fun _ : Unit => a • dilate D r) := by
  induction n generalizing D a with
  | zero => exact ⟨fun _ => (smooth_dilate (h.1 ()) r).const_smul a,h.2.dilate a hr⟩
  | succ n ih =>
    refine ⟨ih h.1 _,?_,?_⟩
    · simp only [dx_smul,dx_dilate (h.diff ()),smul_smul]; exact ih h.2.1 _
    · simp only [dy_smul,dy_dilate (h.diff ()),smul_smul]; exact ih h.2.2 _

namespace Cells
lemma Lines.matched_unscale (hc : c.Lines) (hw : c.NormalizedDeficit w) :
    Matched (liftLine c.upper - c.unscale w) :=
  (hc.1.sub_iff _).mpr ⟨hc.unscaled hw,hw.1.rescale _ _⟩

lemma NormalizedDeficit.subtract (h : c.NormalizedDeficit w) (k : c.NormalizedDeficit u)
    (hν : 0 ≤ ν) : c.DifferenceField w u ν (w-u) := by
  obtain ⟨C,hC⟩ := h.1.sub k.1
  refine ⟨h.2.1.sub k.2.1,fun x => ?_,|C|+1,by positivity,fun x => ?_⟩
  · rw [lap_sub h.2.1.contDiffAt k.2.1.contDiffAt,Pi.sub_apply]
    nlinarith only [(h.2.2 x).2,(k.2.2 x).2]
  exact (hC x trivial).trans (((le_abs_self C).trans (lt_add_one _).le).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))

namespace DifferenceField
variable (hD : c.DifferenceField w u ν D)
include hD

lemma sub (hF : c.DifferenceField w u ν F) : c.DifferenceField w u ν (D-F) := by
  obtain ⟨C,hC,h⟩ := hD.2.2
  obtain ⟨B,hB,k⟩ := hF.2.2
  refine ⟨hD.1.sub hF.1,fun x => ?_,C+B,by positivity,fun x => ?_⟩
  · rw [lap_sub hD.1.contDiffAt hF.1.contDiffAt,Pi.sub_apply]
    linarith only [hD.2.1 x,hF.2.1 x]
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h x) (k x))

lemma mirror (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u) :
    c.DifferenceField w u ν (affineX D (-1) 0) := by
  refine ⟨smooth_affineX hD.1 _ _,fun x => ?_,?_⟩
  · rw [lap_affineX hD.1 (by norm_num) 0,affineX,neg_one_mul,add_zero]
    simpa only [hc.V_even.even,(hw.axial hc).even,(hu.axial hc).even] using hD.2.1 (-x.1,x.2)
  obtain ⟨C,hC,h⟩ := hD.2.2
  exact ⟨C,hC,fun x => h (_,x.2)⟩

lemma zero (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u)
    (hgap : GapAt a) (hd : 0 < d) (ha : d^2 < a) (hν : 0 ≤ ν) (ht : ν*Real.sqrt c.v₀ < d)
    (hz : ∀ z, D (0,z) = 0) : D = 0 := by
  let r := Real.sqrt c.v₀
  have hr : 0 < r := Real.sqrt_pos.mpr hc.v₀_pos
  have hh := (hD.higher hc hw hu hν 2).dilate_tilted 1 hr
  simp only [one_smul] at hh
  have hz' (z) : dilate D r (0,z) = 0 := by simp [dilate,hz]
  have hl (x : Pt) : lap (dilate D r) x = ((liftLine c.upper-c.unscale w) x+
      (liftLine c.upper-c.unscale u) x)*dilate D r x := by
    rw [lap_dilate hD.1,hD.eq,show r^2 = c.v₀ from Real.sq_sqrt hc.v₀_pos.le]
    simp only [unscale,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine,meanPotential,
      dilate,Pi.mul_apply,V]
    unfold r
    rw [mul_div_cancel_left₀ _ hr.ne']
    have := hc.v₀_pos
    field_simp
    ring
  have he := trace_zero hgap hd ha ht (hc.matched_unscale hw) (hc.matched_unscale hu) hh hz' hl
  ext x
  simpa [dilate,mul_div_cancel₀ _ hr.ne'] using congrFun he (x.1/r,x.2/r)

lemma even (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u)
    (hgap : GapAt a) (hd : 0 < d) (ha : d^2 < a) (hν : 0 ≤ ν) (ht : ν*Real.sqrt c.v₀ < d)
    (s z : ℝ) : D (-s,z) = D (s,z) := by
  have he := (hD.sub (hD.mirror hc hw hu)).zero hc hw hu hgap hd ha hν ht
    (fun z => by simp [affineX])
  simpa [affineX] using congrFun (sub_eq_zero.mp he).symm (s,z)

end DifferenceField
end Cells
end Tangential
