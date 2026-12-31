module
public import Proofs.Shear.Map

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Shear
variable (c : Shear)

lemma direct_d (p v : Pt) :
    fderiv ℝ c.φ p v = c.axes.rot (v.1,v.2+c.a p*v.1) := by
  have hl := ((c.smooth.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hk := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=p) |>.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add hl)
  have hh := (c.axes.rot.hasFDerivAt.comp p hk).add_const c.origin
  exact congrArg (fun L : Pt →L[ℝ] ℝ × ℝ => L v) hh.fderiv

lemma back_d (p v : Pt) :
    fderiv ℝ c.φ.symm (c.φ p) (c.axes.rot v) = (v.1,v.2-c.a p*v.1) := by
  have he := fderiv_comp p (c.back.differentiable (by simp) (c.φ p))
    (c.direct.differentiable (by simp) p)
  rw [show ⇑c.φ.symm ∘ ⇑c.φ = id from funext fun x => c.φ.symm_apply_apply x,fderiv_id] at he
  have hi := congrArg (fun L : Pt →L[ℝ] Pt => L (v.1,v.2-c.a p*v.1)) he.symm
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,c.direct_d,
    sub_add_cancel,Prod.mk.eta] using hi

lemma back_e (p : Pt) : fderiv ℝ c.φ.symm (c.φ p) c.axes.e = (1,-c.a p) := by
  rw [Axes.e,back_d];simp
lemma back_d₂ (p : Pt) : fderiv ℝ c.φ.symm (c.φ p) c.axes.d = (0,1) := by
  rw [Axes.d,back_d];simp

lemma x_pull {f : Field} {p : Pt} (hf : DifferentiableAt ℝ f (c.φ p)) :
    dx (f ∘ c.φ) p = fderiv ℝ f (c.φ p) c.axes.e + c.a p * fderiv ℝ f (c.φ p) c.axes.d := by
  have hd := c.direct.differentiable (by simp) p
  rw [dx_eq (hf.comp p hd),fderiv_comp p hf hd,ContinuousLinearMap.comp_apply,direct_d,c.axes.split]
  simp
lemma y_pull {f : Field} {p : Pt} (hf : DifferentiableAt ℝ f (c.φ p)) :
    dy (f ∘ c.φ) p = fderiv ℝ f (c.φ p) c.axes.d := by
  have hd := c.direct.differentiable (by simp) p
  rw [dy_eq (hf.comp p hd),fderiv_comp p hf hd,ContinuousLinearMap.comp_apply,direct_d,c.axes.split]
  simp

lemma push_e {f : Field} {p : Pt} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ c.φ.symm) (c.φ p) c.axes.e = dx f p - c.a p * dy f p := by
  have hi := c.back.differentiable (by simp) (c.φ p)
  rw [fderiv_comp _ (show DifferentiableAt ℝ f (c.φ.symm (c.φ p)) by simpa using hf) hi,
    ContinuousLinearMap.comp_apply,back_e,c.φ.symm_apply_apply,
    show ((1,-c.a p):Pt) = ((1,0):Pt) - c.a p • ((0,1):Pt) by ext <;> simp,
    map_sub,map_smul,dx_eq hf,dy_eq hf,smul_eq_mul]
lemma push_d {f : Field} {p : Pt} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ c.φ.symm) (c.φ p) c.axes.d = dy f p := by
  have hi := c.back.differentiable (by simp) (c.φ p)
  rw [fderiv_comp _ (show DifferentiableAt ℝ f (c.φ.symm (c.φ p)) by simpa using hf) hi,
    ContinuousLinearMap.comp_apply,back_d₂,c.φ.symm_apply_apply,dy_eq hf]

end Shear

end Tangential.Wall
