module
public import Proofs.Interface.Derivative

/-! The inverse flux slope at the origin is independent of the
chosen analytic extension. The two germs agree on all small positive
actions by uniqueness of the centered physical wave. -/
public noncomputable section
namespace Tangential.ActionData
open Set Filter MeasureTheory Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {p q : Line}
variable (h : ActionData c F P)
include h

lemma cubic_slope (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) (hc : 0 < c.cubic p q) :
    HasDerivAt c.k (-c.cubic p q / c.a) 0 := by
  obtain ⟨b⟩ := frame h.lines h.lines.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨d,hd⟩ := hg.law hp hq hc
  obtain ⟨β,hb⟩ := hd.parameter
  obtain ⟨J,_,h0,hJ,he⟩ := hg.flux_extension hd hb
  have ht := h.localLaw.limit
  have h₁ : J ∘ c.k =ᶠ[𝓝[>] 0] id := by
    filter_upwards [Ioo_mem_nhdsGT h.maximum_pos,
      ht.eventually (hg.physical_family hd h.lines.rank_bounds hb),
      ht.eventually (hg.family_solutions hd hb),
      ht.eventually (he.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self))] with j hj hw ha he'
    have hw' := (h.planar.waves.2.1 _ _ hw.1).2
    have hv := (h.physical hj).2
    rw [Cells.flux,← hw',(ha.2.2.2.2.2.1.core h.lines ha.1).stretched_mass ha.1,he'] at hv
    exact hv
  have hk := h.localLaw.analytic.differentiableAt.hasDerivAt
  rw [← h.localLaw.value] at hJ h0
  have h₂ : HasDerivWithinAt id (-c.a/c.cubic p q * deriv c.k 0) (Ioi 0) 0 :=
    (hJ.comp 0 hk).hasDerivWithinAt.congr_of_eventuallyEq h₁.symm h0.symm
  have h₃ := (h₂.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    ((hasDerivAt_id (0:ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have ha := h.lines.a_pos
  have hh : deriv c.k 0 = -c.cubic p q / c.a := by
    field_simp at h₃ ⊢
    linarith only [h₃]
  rwa [hh] at hk

lemma kinetic {j : ℝ} (hj : j ∈ Ico 0 c.jMax) :
    c.k j * sqMass (slab tau) (dy (c.F j)) / tau = j := by
  rcases hj.1.eq_or_lt with he|hp
  · subst j
    simp [Cells.F,sqMass]
  have hi : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
  rw [← (h.profile hi).1.stretched_mass (h.k_pos hi),angular hi,stretch_back (h.k_pos hi)]
  exact (h.physical hi).2

end Tangential.ActionData
