module
public import Proofs.Data.Forward

/-! Reversing the tangent variable. The two forward vanishing results
together avoid any separate invocation of elliptic unique continuation. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set MeasureTheory
open scoped ContDiff
variable {ν : ℝ} {c : Cells} {D w u : Field} {z : ℝ}

def rev (f : Field) : Field := fun x => f (x.1,-x.2)
lemma rev_reg {f : Field} (h : ContDiff ℝ 2 f) : ContDiff ℝ 2 (rev f) :=
  h.comp (contDiff_fst.prodMk contDiff_snd.neg)
lemma rev_eq (f : Field) : rev f = swapField (affineX (swapField f) (-1) 0) := by
  ext; simp [rev,affineX,swapField]
lemma rev_lap {f : Field} (h : ContDiff ℝ 2 f) (x : Pt) :
    lap (rev f) x = lap f (x.1,-x.2) := by
  rw [rev_eq,lap_swap,lap_affineX (smooth_swap h) (by norm_num),lap_swap]
  simp
lemma rev_dy {f : Field} (h : ContDiff ℝ 2 f) (x : Pt) :
    dy (rev f) x = -dy f (x.1,-x.2) := by
  rw [rev_eq,dy_swap,dx_affineX ((smooth_swap h).differentiable (by decide))]
  simp only [dx_swap,swapField,Pi.smul_apply,smul_eq_mul,affineX,neg_one_mul,add_zero]

lemma rev_norm (hw : c.NormalizedDeficit w) : c.NormalizedDeficit (rev w) := by
  obtain ⟨C,hC⟩ := hw.1
  refine ⟨⟨C,fun x _ => hC (x.1,-x.2) trivial⟩,rev_reg hw.2.1,fun x => ?_⟩
  rw [rev_lap hw.2.1]
  exact hw.2.2 (x.1,-x.2)

lemma rev_diff (h : c.DifferenceField w u ν D) : c.DifferenceField (rev w) (rev u) ν (rev D) := by
  obtain ⟨C,hC,hg⟩ := h.2.2
  refine ⟨rev_reg h.1,fun x => ?_,C,hC,fun x => ?_⟩
  · rw [rev_lap h.1]; exact h.2.1 (x.1,-x.2)
  · simpa only [rev,abs_neg] using hg (x.1,-x.2)

lemma rev_observe (h : ContDiff ℝ 2 D) (z : ℝ) :
    sectionData (rev D) (-z) = (observe D z,-observe (dy D) z) := by
  simp only [sectionData,observe,dot,row,rev_dy h,rev,neg_neg,neg_mul,integral_neg]

lemma rev_Phi (h : ContDiff ℝ 2 D) (hz : sectionData D z = 0) :
    Phi (rev D) (-z) = -Phi D z := by
  have hh := rev_observe h z
  have hz' := hz
  rw [data_eq,Prod.mk_eq_zero] at hz'
  rw [hz'.1,hz'.2,neg_zero] at hh
  rw [Phi_zero D z hz,Phi_zero (rev D) (-z) hh]
  simp only [dot,row,rev_dy h,rev,neg_neg,neg_mul,integral_neg]

theorem Background.rigidity (h : Background c w u) (hD : c.DifferenceField w u ν D)
    (hn : 0 ≤ ν) (ht : 2*ν < 1/20) (he : Even D) (hz : sectionData D z = 0) :
    D = 0 := by
  have hg : Background c (rev w) (rev u) := ⟨h.lines,h.ranks,rev_norm h.left,rev_norm h.right⟩
  have her : Even (rev D) := fun _ _ => he _ _
  have h1 := (h.scalar hD hn ht he).nonpos z
  have h2 := (hg.scalar (rev_diff hD) hn ht her).nonpos (-z)
  have hr := rev_Phi hD.1 hz
  have hh : Phi D z = 0 := by linarith
  have hh' : Phi (rev D) (-z) = 0 := by linarith
  ext ⟨s,t⟩
  rcases le_total z t with hy|hy
  · exact h.forward hD hn ht he hh hy s
  simpa only [rev,neg_neg,Pi.zero_apply] using hg.forward (rev_diff hD) hn ht her hh' (neg_le_neg hy) s

end Tangential.Data
