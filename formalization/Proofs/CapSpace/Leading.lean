module
public import Proofs.CapSpace.Uniform

/-! Convergence in the section norm, uniformly in the slow variable and on the closed action disk. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

variable {U V : ℝ → Data} {L : Set Point}

def frozen (d : Built g c A I₀) := data (d.coeff.u 0) (d.coeff.v 0)
def frozenCol (d : Built g c A I₀) (q : Point) :=
  data (step q (d.coeff.u 0)) (step q (d.coeff.v 0))

lemma estimate_sub (hu : PhaseLine.Uniform L I₀ 0 U) (hv : PhaseLine.Uniform L I₀ 0 V)
    (he : PhaseLine.Uniform L I₀ 1 (U-V)) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖pack (U h p)-pack (V h p)‖ ≤ C*h := by
  obtain ⟨C,hC,hb⟩ := norm_rate he
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hu.family,hv.family] with h hh h₁ h₂ p hp
  rw [← sub (PhaseLine.square h₁.param (hu.cover hp)) (PhaseLine.square h₂.param (hv.cover hp))]
  simpa only [pow_one] using! hh p hp

lemma comparison (d : Built g c A I₀) :
    PhaseLine.Uniform (PhaseInterior.patch g c) I₀ 0 (polU d 0) ∧
    PhaseLine.Uniform (PhaseInterior.patch g c) I₀ 1 (pos d - polU d 0) :=
  ⟨⟨zone_patch d,Eventually.of_forall fun t => narrow (pol_reg d 0 t).1,
    (PhaseWindow.compareW d 0).right⟩,
   ⟨zone_patch d,d.valid.mono fun t ht => (profile d ht).sub (narrow (pol_reg d 0 t).1),
    (PhaseWindow.compareW d 0).error⟩⟩

lemma together {U' V' : ℝ → Data}
    (hu : ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖pack (U h p)-pack (U' h p)‖ ≤ C*h)
    (hv : ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖pack (V h p)-pack (V' h p)‖ ≤ C*h) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀,
      ‖data (U h) (V h) p - data (U' h) (V' h) p‖ ≤ C*h := by
  obtain ⟨C,hC,hb⟩ := hu
  obtain ⟨D,hD,hd⟩ := hv
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hb,hd] with h hh ht p hp
  rw [Prod.norm_def,max_le_iff,add_mul]
  exact ⟨(hh p hp).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (ht p hp))),
    (ht p hp).trans (le_add_of_nonneg_left ((norm_nonneg _).trans (hh p hp)))⟩

lemma estimate (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ‖sheet d h p - frozen d p‖ ≤ C*h := by
  simpa only [polU,polV,PhaseStep.trunc_zero] using! together
    (estimate_sub (position d) (comparison d).1 (comparison d).2)
    (estimate_sub (conjugate d) (truncated d 0) (mov d 0))

lemma frozen_reg (d : Built g c A I₀) (hp : p ∈ zone I₀) : ContDiffAt ℝ ∞ (frozen d) p :=
  data_reg (d.coeff.regular d.act d.geo 0).family (d.coeff.momentum d.act d.geo 0).family
    (zone_patch d hp).1

lemma estimate_step (hu : PhaseLine.Uniform L I₀ 0 U) (hv : PhaseLine.Uniform L I₀ 0 V)
    (he : PhaseLine.Uniform L I₀ 1 (U-V)) (q : Point) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀,
      ‖pack (step q (U h) p)-pack (step q (V h) p)‖ ≤ C*h := by
  obtain ⟨C,hC,hb⟩ := norm_rate (he.next q)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hu.family,hv.family] with h hh h₁ h₂ p hp
  have hp' := hu.cover hp
  have hw : step q (U h-V h) p = step q (U h) p - step q (V h) p := by
    funext s
    simp only [step,Pi.sub_apply,fderiv_fun_sub (h₁.param.base.diff hp' s)
      (h₂.param.base.diff hp' s),sub_apply]
  rw [← sub (PhaseLine.square (h₁.next q).param hp') (PhaseLine.square (h₂.next q).param hp'),← hw]
  simpa only [pow_one] using! hh p hp

lemma estimate_col (d : Built g c A I₀) (q : Point) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀,
      ‖col d h q p - frozenCol d q p‖ ≤ C*h := by
  simpa only [polU,polV,PhaseStep.trunc_zero] using! together
    (U:=sliced q (pos d)) (V:=sliced q (mom d))
    (U':=sliced q (polU d 0)) (V':=sliced q (polV d 0))
    (estimate_step (position d) (comparison d).1 (comparison d).2 q)
    (estimate_step (conjugate d) (truncated d 0) (mov d 0) q)

end Tangential.CapSpace
