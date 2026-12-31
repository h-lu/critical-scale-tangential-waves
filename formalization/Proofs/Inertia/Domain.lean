module
public import Proofs.Inertia.Sections

/-! The real and complex doubled form domains are stable under their respective scalar fields. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap
open DeformMove

variable {Z W : Field} {T β : ℝ} {v w : Double} {x y : CDouble}

lemma plane_add (hz : UnitFrame W Z) (hv : planeD Z v) (hw : planeD Z w) : planeD Z (v+w) :=
  ⟨hv.1.add hw.1,hv.2.1.add hw.2.1,
    Link.add hv.2.2 hw.2.2 hz (plane_slices hv.1) (plane_slices hw.1)⟩

lemma plane_scalar (hv : planeD Z v) (a : ℝ) : planeD Z (a • v) :=
  ⟨hv.1.smul _,hv.2.1.smul _,Link.smul hv.2.2 _⟩

lemma twist_add (hz : UnitFrame W Z) (hx : twistD T β Z x) (hy : twistD T β Z y) :
    twistD T β Z (x+y) := by
  refine ⟨hx.1.add hy.1,hx.2.1.add hy.2.1,?_⟩
  simp only [Prod.fst_add,Prod.snd_add,reJet_add,imJet_add]
  exact ⟨Link.add hx.2.2.1 hy.2.2.1 hz (complex_slices hx.1).1 (complex_slices hy.1).1,
    Link.add hx.2.2.2 hy.2.2.2 hz (complex_slices hx.1).2 (complex_slices hy.1).2⟩

lemma twist_scalar (hz : UnitFrame W Z) (hx : twistD T β Z x) (a : ℂ) :
    twistD T β Z (a • x) := by
  refine ⟨hx.1.smul _,hx.2.1.smul _,?_⟩
  simp only [Prod.smul_fst,Prod.smul_snd,reJet_smul,imJet_smul,Prod.fst_add]
  have hs := complex_slices hx.1
  exact ⟨Link.add (Link.smul hx.2.2.1 _) (Link.smul hx.2.2.2 _) hz (hs.1.smul _) (hs.2.smul _),
    Link.add (Link.smul hx.2.2.1 _) (Link.smul hx.2.2.2 _) hz (hs.1.smul _) (hs.2.smul _)⟩

lemma diagonal {F f : Field} (hf : Frame F Z) (h : ∀ z, ∃ a : ℝ, ∀ s, f (s,z) = a*Z (s,z)) :
    reflect Z f = f := by
  funext p
  obtain ⟨a,ha⟩ := h p.2
  have he : proj Z f p.2 = a := by
    simp only [proj,ha,mul_assoc,integral_const_mul]
    rw [show (∫ s, Z (s,p.2)*Z (s,p.2)) = 1 from hf.unit _,mul_one]
  rw [reflect,he,show f p = a*Z p from ha _]
  ring

lemma diagonal_c {F : Field} {f : CField} (hf : Frame F Z)
    (h : ∀ z, ∃ a : ℂ, ∀ s, f (s,z) = a*Z (s,z)) :
    reflect Z (Complex.re ∘ f) = (Complex.re ∘ f) ∧
    reflect Z (Complex.im ∘ f) = (Complex.im ∘ f) := by
  constructor
  · apply diagonal hf
    intro z
    obtain ⟨a,ha⟩ := h z
    exact ⟨a.re,fun s => by simp [ha]⟩
  · apply diagonal hf
    intro z
    obtain ⟨a,ha⟩ := h z
    exact ⟨a.im,fun s => by simp [ha]⟩

lemma diagonal_twist {v : CJet} {F : Field} (hf : Frame F Z) (hv : TwistDomain T β v)
    (h : ∀ z, ∃ a : ℂ, ∀ s, v.1 (s,z) = a*Z (s,z)) :
    twistD T β Z (v,v) := by
  have he := diagonal_c hf h
  exact ⟨hv,hv,EventuallyEq.of_eq he.1.symm,EventuallyEq.of_eq he.2.symm⟩

end Tangential.Inertia

