module
public import Proofs.SectionBlend.Pieces

/-! The periodically assembled profile has uniform exponential bounds in the fast coordinates. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

variable {L T h : ℝ} {F : ℝ → Field}

lemma node_period (hf : Function.Periodic F T) (ht : h*L = T) (x : ℝ) (p : Pt) :
    node h (x+L) F (p.1,p.2+L) = node h x F p := by
  rw [node_apply,node_apply,mul_add,ht,hf]
  simp only [add_sub_add_right_eq_sub]

lemma blend_period (hf : Function.Periodic F T) (ht : h*L = T) (hl : 1 ≤ L) :
    Period (blend (Mesh.choose L) h F) L := by
  obtain ⟨i,hi⟩ := Mesh.closes hl
  let m := Mesh.choose L
  funext p
  have he : m.anchor (p.2+L) = m.anchor p.2+L := m.translate hi p.2
  change piece m.w h (m.anchor (p.2+L)) F (p.1,p.2+L) = piece m.w h (m.anchor p.2) F p
  rw [he,piece_apply,piece_apply,add_right_comm (m.anchor p.2) L m.w,
    node_period hf ht,node_period hf ht,weight_apply,weight_apply,add_sub_add_right_eq_sub]

lemma weight_control : Control 0 weight := by
  have h := regular_ramp.vertical (a:=fun _ : ℝ => (1:ℝ)) (by simp)
  simp only [one_mul] at h
  exact h.move id (fun x => -x)

def pieces (m : ℕ → Mesh) (h : Steps) (F : ℕ → ℝ → Field) (i : ℕ × ℝ) :=
  piece (m i.1).w (h i.1) i.2 (F i.1)

lemma controlled {F : ℕ → ℝ → Field} (hf : Family T F) (m : ℕ → Mesh) (h : Steps) :
    ∃ a > 0, Control (-a) (fun n => blend (m n) (h n) (F n)) := by
  obtain ⟨a,ha,hb⟩ := hf.estimates
  have hk : Control (-a) (fun i : ℕ × ℝ => F i.1 i.2) := by
    refine ordered (fun i => hf.smooth _ _) (fun i j => ?_)
    obtain ⟨C,hC,hc⟩ := hb i j
    exact ⟨C,hC,fun n => hc _ _⟩
  have hn (x : ℕ × ℝ → ℝ) : Control (-a) (fun i => node (h i.1) (x i) (F i.1)) :=
    hk.move (fun i => (i.1,h i.1*x i)) (fun i => -x i)
  have hw : Control 0 (fun i : ℕ × ℝ => weight i.2) :=
    weight_control.localize (fun i _ => ⟨i.2,EventuallyEq.rfl⟩)
  have hp : Control (-a) (pieces m h F) :=
    (hn Prod.snd).add (hw.mul ((hn (fun i => i.2+(m i.1).w)).sub (hn Prod.snd)))
  exact ⟨a,ha,hp.localize fun n p => ⟨(n,(m n).anchor p.2),germ _ _ _ _⟩⟩

end Tangential.SectionBlend
