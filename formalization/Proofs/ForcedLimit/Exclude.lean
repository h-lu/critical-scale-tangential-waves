module
public import Proofs.ForcedLimit.Sides

/-! A bounded mark must have zero limiting data. Growth and uniqueness exclude such a limit. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


open ModeLocate

def Detected (a : ℝ) (f : Field) :=
  ∀ d > 0, ∀ C : ℝ, (∀ p, |f p| ≤ exp (a*|p.2|+(C-d*|p.1|))) →
    (¬ ∀ p, |f p| ≤ exp (a*p.2+(C-d*|p.1|))) ∧
    (¬ ∀ p, |f p| ≤ exp (-(a*p.2)+(C-d*|p.1|))) ∧
    ∀ t, sectionData f t ≠ 0

lemma detects (hσ : Rate c σ) (k : ModeReverse.Limit c W R 1 f) :
    Detected (σ (c.stress W 0)) f := by
  intro d hd C h
  refine ⟨k.exclude hσ hd,k.exclude_back hσ hd,fun t => ?_⟩
  have hg := (k.conclusion hσ hd h).2.2 rfl t
  simpa using hg 1 ⟨zero_le_one,le_rfl⟩

namespace Scene
variable (e : Scene g c A B H U V F R₀ ξ M b σ T Q K P y s W f)
include e

lemma exclude (h : Detected (σ (c.stress W 0)) f) : False := by
  obtain ⟨hr,hl,hz⟩ := h _ (mul_pos b.apos (inv_pos.mpr e.unit)) _ e.absolute
  have hx : ∃ x, ∀ᶠ n in atTop, x ≤ displacement H M Q n := by
    by_contra! hn
    exact hr (e.right hn)
  have hy : ∃ y, ∀ᶠ n in atTop, displacement H M Q n ≤ y := by
    by_contra! hn
    exact hl (e.left hn)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨z,hy⟩ := hy
  have hm : ∀ᶠ n in atTop, displacement H M Q n ∈ Icc x z := hx.and hy
  obtain ⟨k,_,N,hN,ht⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
  exact hz _ ((e.subseq hN).zero (ht.const_mul (g.b c y)))

theorem impossible (hv : Follows (potentials g (g.b c y) H (base Q) V)
    (Deformation.potential c W)) : False := by
  obtain ⟨R,k⟩ := e.linearized hv
  exact e.exclude (detects e.weights.rate k)

end Scene

theorem eigen (r : Run g c A B H U (fields g H U J) F R₀ ξ M b σ T Q K)
    (hj : Tendsto J atTop (𝓝 0)) : False := by
  obtain ⟨P⟩ := Wall.Layer.patch_exists r.geo
  obtain ⟨N,hN,y,s,W,f,e⟩ := r.extract P
  exact e.impossible (ModeAxis.limit e.focus e.planar.1 e.upper (hj.comp hN.tendsto_atTop) e.cell)

end Tangential.ForcedLimit
