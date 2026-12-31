module
public import Proofs.ThreeModes.Along

/-! The full spectral window in the frozen oscillation statement. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}

variable {l : Fin 3 → ℝ}
open ModePeak ModeDecay

open ModeWeight
variable {σ : Line} {T : ℕ → Line} {I : ℕ → ℕ}


theorem window (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hξ : GaussianCutoff ξ) (hB : 0 < B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Small fun h =>
      2*√h < g.r₀ ∧ ∀ u, g.BoundedLayer A B h u → ∀ D ≥ C, g.Window c A ξ δ D h u := by
  obtain ⟨d,hd,ht⟩ := TraceWindow.indexed hc hg hu hB hξ
  obtain ⟨r,C,hr,hC,hgaps⟩ := spacing hc hg hu hB hξ
  have hδ := lt_min hd hr
  have hw := WindowTest.existence hc hg hu hB hδ
  refine ⟨_,C,hδ,hC,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp ht,small_iff.mp hgaps,small_iff.mp hw,ModePeak.step hg]
    with h htrace hgap hex hs
  refine ⟨hs.window.trans_lt (half_lt_self hg.tubular.1),fun u hv D hD =>
    ⟨hv.1.spectrum hg,fun i hi hl => ?_,hex u hv⟩⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
  obtain ⟨hf,hm⟩ := htrace u hv i hi h₁
  exact ⟨hf,hm,(exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hD) hs.pos.le)).trans
    (hgap u hv i hi h₂)⟩

end Tangential.ThreeModes
