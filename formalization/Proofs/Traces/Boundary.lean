module
public import Proofs.Traces.Clip

/-! Only the normal traces of orders zero, one and two need to be
checked at a flat cut. -/
public noncomputable section
namespace Tangential.Certificate
open Set

variable {f r : Field} {c : ℝ}

private lemma coords {L : Pt →L[ℝ] ℝ} (h : L (1,0) = 0) (g : L (0,1) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have he : v = v.1 • ((1,0):Pt) + v.2 • ((0,1):Pt) := by ext <;> simp
  calc
    L v = L (v.1 • ((1,0):Pt) + v.2 • ((0,1):Pt)) := congrArg L he
    _ = 0 := by rw [map_add,map_smul,map_smul,h,g]; simp

lemma vanish_partial (hf : ContDiff ℝ 2 f) (h : ∀ p, r p = c → f p = 0)
    (hx : ∀ p, r p = c → dx f p = 0) (hy : ∀ p, r p = c → dy f p = 0)
    (hxx : ∀ p, r p = c → dx (dx f) p = 0) (hxy : ∀ p, r p = c → dx (dy f) p = 0)
    (hyy : ∀ p, r p = c → dy (dy f) p = 0) : Vanishes r c f := by
  refine ⟨hf,h,fun p hp => ?_,fun p hp => ?_⟩
  · have h₁ := hf.differentiable (by decide) p
    exact coords ((dx_eq h₁).symm.trans (hx p hp)) ((dy_eq h₁).symm.trans (hy p hp))
  have h₁ : fderiv ℝ (dx f) p = 0 := by
    apply coords
    · rw [← dx_eq (diff_dx hf p),hxx _ hp]
    rw [← dy_eq (diff_dx hf p),← commute hf,hxy _ hp]
  have h₂ : fderiv ℝ (dy f) p = 0 := by
    apply coords
    · rw [← dx_eq (diff_dy hf p),hxy _ hp]
    rw [← dy_eq (diff_dy hf p),hyy _ hp]
  apply ContinuousLinearMap.ext
  intro v
  exact coords (by rw [← fderiv_dx hf,h₁]; rfl) (by rw [← fderiv_dy hf,h₂]; rfl)

lemma traceX (h : ∀ p : Pt, |p.1| = c → f p = 0) (p : Pt) (hp : |p.1| = c) :
    dy f p = 0 := by
  rw [dy,show (fun t => f (p.1,t)) = fun _ => 0 from funext fun t => h (p.1,t) hp]
  simp

lemma traceY (h : ∀ p : Pt, |p.2| = c → f p = 0) (p : Pt) (hp : |p.2| = c) :
    dx f p = 0 := by
  rw [dx,show (fun t => f (t,p.2)) = fun _ => 0 from funext fun t => h (t,p.2) hp]
  simp

lemma vanish_X (hf : ContDiff ℝ 2 f) (h : ∀ p : Pt, |p.1| = c → f p = 0)
    (h₁ : ∀ p : Pt, |p.1| = c → dx f p = 0) (h₂ : ∀ p : Pt, |p.1| = c → dx (dx f) p = 0) :
    Vanishes (fun p => |p.1|) c f :=
  vanish_partial hf h h₁ (traceX h) h₂ (by rw [commute hf]; exact traceX h₁) (traceX (traceX h))

lemma vanish_Y (hf : ContDiff ℝ 2 f) (h : ∀ p : Pt, |p.2| = c → f p = 0)
    (h₁ : ∀ p : Pt, |p.2| = c → dy f p = 0) (h₂ : ∀ p : Pt, |p.2| = c → dy (dy f) p = 0) :
    Vanishes (fun p => |p.2|) c f :=
  vanish_partial hf h (traceY h) h₁ (traceY (traceY h)) (traceY h₁) h₂

namespace Vanishes
variable (h : Vanishes r c f)
include h

lemma second_clip (hr : Continuous r) (p v w : Pt) :
    fderiv ℝ (fderiv ℝ (clip r c f)) p v w = clip r c (fun x =>
      fderiv ℝ (fderiv ℝ f) x v w) p := by
  have h₁ := (h.smooth.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  rw [fderiv_eq (clip_D hr (h.smooth.differentiable (by decide)) h.zero h.first),
    (clip_D hr h₁ h.first h.second p).fderiv]
  unfold clip
  split <;> rfl

lemma xx (hr : Continuous r) : dx (dx (clip r c f)) = clip r c (dx (dx f)) := by
  ext p
  rw [dx_eq (diff_dx (h.smooth_clip hr) p),fderiv_dx (h.smooth_clip hr),h.second_clip hr]
  exact congrArg (fun F : Field => clip r c F p) (funext fun x => by
    rw [← fderiv_dx h.smooth,← dx_eq (diff_dx h.smooth x)])

lemma yy (hr : Continuous r) : dy (dy (clip r c f)) = clip r c (dy (dy f)) := by
  ext p
  rw [dy_eq (diff_dy (h.smooth_clip hr) p),fderiv_dy (h.smooth_clip hr),h.second_clip hr]
  exact congrArg (fun F : Field => clip r c F p) (funext fun x => by
    rw [← fderiv_dy h.smooth,← dy_eq (diff_dy h.smooth x)])

end Vanishes
end Tangential.Certificate
