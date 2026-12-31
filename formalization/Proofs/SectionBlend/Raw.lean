module
public import Proofs.SectionBlend.Limit

/-! An uncut periodic positive section assembled at the scale of the physical sequence. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

open SmoothLimit TubeLimit
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a : Steps}
  {u : Solutions} {N : ℕ → ℕ} {W R : Field} {y : ℝ}

def mesh (g : Geometry) (h : Steps) (n : ℕ) := Mesh.choose (g.ell / h n)

def raw (hc : c.Planar) (g : Geometry) (A : ℝ → Field) (h : Steps) (u : Solutions) (n : ℕ) :=
  blend (mesh g h n) (h n) (samples hc g A h u n)

def window (F : Solutions) (h a : Steps) (n : ℕ) := shift (F n) (center h a n)

structure Raw (g : Geometry) (c : Cells) (A : ℝ → Field) (h : Steps) (u F : Solutions) : Prop where
  pos : ∀ n p, 0 < F n p
  decay : ∃ d > 0, Control (-d) F
  period : ∀ᶠ n in atTop, Period (F n) (g.ell/h n)
  limit : ∀ N : ℕ → ℕ, StrictMono N → ∀ y : ℝ, ∀ a : Steps, Tendsto a atTop (𝓝 y) →
    ∀ W R, LocalSmooth (seen g A (h ∘ N) a (u ∘ N)) W → Pick c W R →
      Points (window (F ∘ N) (h ∘ N) a) (zoom (scale g y) R)

lemma raw_exists (hc : c.Planar) (hg : g.Admissible) (hh : Tendsto h atTop (𝓝[>] 0))
    (A : ℝ → Field) (u : Solutions) : Raw g c A h u (raw hc g A h u) := by
  have hf := family hc hg A h u
  obtain ⟨hl,hp⟩ := tendsto_nhdsWithin_iff.mp hh
  refine ⟨fun n => blend_pos (hf.pos n) _ _,controlled hf (mesh g h) h,?_,?_⟩
  · filter_upwards [hp,hl.eventually (ge_mem_nhds hg.length)] with n hn hy
    have h₀ : 0 < h n := hn
    exact blend_period (hf.period n) (mul_div_cancel₀ g.ell h₀.ne') ((one_le_div h₀).mpr hy)
  intro N hN y a ha W R hv hr
  have ht := tracking hc hg hN.tendsto_atTop (hl.comp hN.tendsto_atTop) ha hv hr
  exact blend_limit ht (hN.tendsto_atTop.eventually hp) (mesh g h ∘ N)

end Tangential.SectionBlend
