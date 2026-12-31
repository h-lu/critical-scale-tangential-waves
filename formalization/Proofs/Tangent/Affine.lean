module
public import Proofs.Tangent.Control

/-! Projection calculus for a periodic part plus z times a periodic
part. These variations need only decay normally on bounded windows. -/
@[expose] public noncomputable section
namespace Tangential.Tangent
open Set Filter Tail MeasureTheory
open scoped ContDiff Topology
variable {c : Cells} {T : ℝ} {D W v : Field} {φ : Line}

def Affine (T : ℝ) (D : Field) : Prop :=
  ∃ f g, Core T f ∧ Core T g ∧ D = f + zMul g

lemma Motion.affine (h : Motion c T W v) (hc : c.Lines) : Affine T (field W v T) := by
  refine ⟨v,_,h.core,((h.cell.core hc.isUpper h.period).second.smul (-1/T)),?_⟩
  ext p
  simp only [field,physicalVariation,zMul,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

namespace Affine
variable (h : Affine T D)
include h

lemma mul (hw : Core T W) : Affine T (W*D) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  refine ⟨_,_,hw.mul hf,hw.mul hg,?_⟩
  rw [zMul,zMul,mul_add,mul_left_comm W (Prod.snd : Field)]

lemma second : Affine T (dy D) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  refine ⟨_,_,hf.second.add hg,hg.second,?_⟩
  rw [dy_add hf.diff (show Differentiable ℝ (zMul g) from differentiable_snd.mul hg.diff)]
  ext p
  rw [Pi.add_apply,zMul.dy_eq hg.diff,Pi.add_apply,Pi.add_apply,add_assoc]
  rfl

lemma freeze (z : ℝ) : ∃ f, Core T f ∧ ∀ s, D (s,z) = f (s,z) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  exact ⟨_,hf.add (hg.smul z),fun _ => rfl⟩

lemma int (hφ : NormalDecay (liftLine φ)) (z : ℝ) : Integrable (fun s => D (s,z)*φ s) := by
  obtain ⟨f,hf,he⟩ := h.freeze z
  simp_rw [he]
  exact (hf.decay.prod hφ).slice z

lemma proj_d (hφ : NormalDecay (liftLine φ)) (z : ℝ) :
    HasDerivAt (proj φ D) (proj φ (dy D) z) z := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have hi {w : Field} (hw : Core T w) (t : ℝ) :
      Integrable (fun s => w (s,t)*φ s) := (hw.decay.prod hφ).slice t
  have he : proj φ (f + zMul g) = fun t => proj φ f t + t*proj φ g t := by
    ext t
    simp only [proj,zMul,Pi.add_apply,Pi.mul_apply,add_mul,mul_assoc]
    rw [integral_add (hi hf t) ((hi hg t).const_mul t),integral_const_mul]
  have hd := (proj_deriv hf.diff hf.decay hf.second.decay hφ z).add
    ((hasDerivAt_id' z).fun_mul (proj_deriv hg.diff hg.decay hg.second.decay hφ z))
  rw [he]
  convert hd using 1
  rw [dy_add hf.diff (show Differentiable ℝ (zMul g) from differentiable_snd.mul hg.diff)]
  simp only [proj,Pi.add_apply,zMul.dy_eq hg.diff,add_mul,mul_assoc,one_mul]
  have hj : Integrable (fun s => g (s,z)*φ s + z*(dy g (s,z)*φ s)) :=
    (hi hg z).add ((hi hg.second z).const_mul z)
  rw [integral_add (hi hf.second z) hj,
    integral_add (hi hg z) ((hi hg.second z).const_mul z),integral_const_mul]

lemma equation (hc : c.Lines) (hw : Core T W) (hj : ChordField c T W W D) (z : ℝ) :
    proj c.φplus (dy (dy D)) z =
      c.μ^2*proj c.φplus D z - 2*proj c.φplus (W*D) z := by
  obtain ⟨f,hf,he⟩ := h.freeze z
  have h₁ (s : ℝ) : dx D (s,z) = dx f (s,z) := by simp only [dx,he]
  have h₂ (s : ℝ) : dx (dx D) (s,z) = dx (dx f) (s,z) := by
    change deriv (fun t => dx D (t,z)) s = deriv (fun t => dx f (t,z)) s
    simp only [h₁]
  have hφ := hc.upper_mode.1
  have hm := hφ.decay hc.isUpper.confines
  have hx := mode_x hc hφ (c2 hf.smooth) hf.decay hf.first.decay hf.first.first.decay z
  have hi : Integrable (fun s => f (s,z)*deriv (deriv c.φplus) s) :=
    (hf.decay.prod (hφ.second_decay hc.isUpper.confines hc.1)).slice z
  have hu : Integrable (fun s => dx (dx f) (s,z)*c.φplus s) :=
    (hf.first.first.decay.prod hm).slice z
  have ha := (h.int hm z).const_mul (c.μ^2)
  have hb := ((h.mul hw).int hm z).const_mul (2:ℝ)
  have hk : Integrable (fun s => c.μ^2*(D (s,z)*c.φplus s)-2*((W*D) (s,z)*c.φplus s)) :=
    ha.sub hb
  apply add_right_cancel (b:=proj c.φplus (dx (dx f)) z)
  conv_rhs => rw [hx]
  unfold proj
  rw [← integral_const_mul,← integral_const_mul,← integral_sub ha hb,← integral_add hk hi,
    ← integral_add (h.second.second.int hm z) hu]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hh := hj.eq (s,z)
  simp only [lap,Pi.add_apply,chord,h₂] at hh
  simp only [← he,Pi.mul_apply]
  linear_combination c.φplus s * hh + D (s,z) * (hφ.2.2.2 s)

end Affine
end Tangential.Tangent
