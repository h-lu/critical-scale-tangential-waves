module
public import Proofs.SectionBlend.Mesh

/-! Two neighboring translates and a common smooth formula across each mesh seam. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

def weight (x : ℝ) : Field := shift (transverse (ramp (1/2))) (-x)

def node (h x : ℝ) (F : ℝ → Field) := shift (F (h*x)) (-x)

def piece (w h x : ℝ) (F : ℝ → Field) :=
  node h x F + weight x * (node h (x+w) F - node h x F)

def blend (m : Mesh) (h : ℝ) (F : ℝ → Field) : Field :=
  fun p => piece m.w h (m.anchor p.2) F p

variable {m : Mesh} {w h x L T : ℝ} {F : ℝ → Field} {p : Pt}

lemma weight_apply : weight x p = ramp (1/2) (p.2-x) := by
  simp only [weight,shift,transverse,sub_eq_add_neg]

lemma weight_mem : weight x p ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma node_apply : node h x F p = F (h*x) (p.1,p.2-x) := by
  simp only [node,shift,sub_eq_add_neg]

lemma piece_apply : piece w h x F p = (1-weight x p)*node h x F p +
    weight x p * node h (x+w) F p := by
  simp only [piece,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  ring

lemma seam (hl : 1/2 ≤ w) (ht : x-1/8 < p.2) (hu : p.2 < x) :
    piece w h (x-w) F p = piece w h x F p := by
  have h₀ : weight x p = 0 := by
    rw [weight_apply]
    exact ramp_left (by norm_num) (by linarith)
  have h₁ : weight (x-w) p = 1 := by
    rw [weight_apply]
    exact ramp_right (by norm_num) (by linarith)
  simp only [piece_apply,h₀,h₁,sub_add_cancel,sub_self,zero_mul,zero_add,
    sub_zero,one_mul,add_zero]

lemma germ (m : Mesh) (h : ℝ) (F : ℝ → Field) (p : Pt) :
    blend m h F =ᶠ[𝓝 p] piece m.w h (m.anchor p.2) F := by
  obtain ⟨hl,hu⟩ := m.interval p.2
  have ht : m.anchor p.2-1/8 < p.2 := by linarith
  filter_upwards [(continuous_snd.tendsto p).eventually (Ioo_mem_nhds ht hu)] with q hq
  obtain ⟨h₁,h₂⟩ : m.anchor p.2-1/8 < q.2 ∧ q.2 < m.anchor p.2+m.w := hq
  rw [blend]
  rcases le_or_gt (m.anchor p.2) q.2 with he|he
  · rw [m.right he h₂]
  rw [m.left (by linarith [m.lower] : m.anchor p.2-m.w ≤ q.2) he]
  exact seam m.lower h₁ he

lemma blend_pos (hf : ∀ y p, 0 < F y p) (m : Mesh) (h : ℝ) (p : Pt) :
    0 < blend m h F p := by
  have hn (x) : 0 < node h x F p := hf _ _
  let x := m.anchor p.2
  obtain ⟨ha,hb⟩ := weight_mem (x:=x) (p:=p)
  rw [blend,piece_apply]
  rcases eq_or_lt_of_le hb with he|he
  · change 0 < (1-weight x p)*node h x F p + weight x p * node h (x+m.w) F p
    rw [he,sub_self,zero_mul,zero_add,one_mul]
    exact hn _
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) (hn _)) (mul_nonneg ha (hn _).le)

end Tangential.SectionBlend
