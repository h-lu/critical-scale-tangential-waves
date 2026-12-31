module
public import Proofs.Floquet.Flux

/-! Green's identity on the exact weak form domain. The multiplier
disappears from the products in the current. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
variable {T β k a : ℝ} {f : CJet} {v : CField} {U : Field} {x y : Space T}

lemma div_eq (f : CJet) (h : TwistEquation T β U a v) :
    dot f.2.1 (cDx v) + dot f.1 (cDx (cDx v)) + (dot f.2.2 (cdy v) + dot f.1 (cdy (cdy v))) =
      pairing U f (cjet v) - a • dot f.1 v := by
  obtain ⟨hr,_,_,he,hg⟩ := equation_iff.mp h
  have h1 := hr.differentiable (by decide)
  have h2 := (reg_cDx (m:=1) hr (by decide)).differentiable one_ne_zero
  have h3 := (reg_cdy (m:=1) hr (by decide)).differentiable one_ne_zero
  ext p
  have hh := he p
  have hi := hg p
  simp only [lap,Pi.add_apply,Function.comp_apply] at hh hi
  simp only [pairing,cjet,dot,re_cDx h2,im_cDx h2,re_cdy h3,im_cdy h3,re_cDx h1,
    im_cDx h1,re_cdy h1,im_cdy h1,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Function.comp_apply]
  linear_combination (f.1 p).re*hh + (f.1 p).im*hi

lemma green_weak (hU : Matched U) (hf : TwistDomain T β f)
    (hv : TwistEquation T β U a v) (hx : Rep k x f.1) (hy : Rep k y v) :
    E T U f (cjet v) = a*(⟪x,y⟫_ℂ).re := by
  have ht := hf.1
  have hp := hv.2.1
  have hr := hv.domain ht hU
  have hi := pairing_int hU hf hr
  have hj := (dot_int hf.l2 hr.l2).const_mul a
  have h1 := dot_period hf.2.2.1 hp.dx
  have h2 := dot_period hf.2.1 hp.dx.dx
  have h3 := dot_period hf.2.2.2.1 hp.dy
  have h4 := dot_period hf.2.1 hp.dy.dy
  have add {A B : Field} (h : Period A T) (k : Period B T) : Period (A+B) T :=
    funext fun p => congrArg₂ (·+·) (congrFun h p) (congrFun k p)
  have hh := div_zero (flux_x hf hv.1) (flux_y hf hv.1) ht (dot_period hf.2.1 hp.dx)
    (dot_period hf.2.1 hp.dy) (add (add h1 h2) (add h3 h4))
    (dot_int hf.l2 hr.x) (dot_int hf.l2 hr.y) (by rw [div_eq f hv]; exact hi.sub hj)
  rw [div_eq f hv] at hh
  rw [hx.inner hy,E,← integral_const_mul]
  exact sub_eq_zero.mp ((integral_sub hi hj).symm.trans hh)

end Tangential.Floquet
