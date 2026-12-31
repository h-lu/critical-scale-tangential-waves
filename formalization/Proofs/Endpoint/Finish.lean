module
public import Proofs.Endpoint.Primitive
public import Proofs.Endpoint.Sum

/-! The entire Endpoint clause in the joint statement and Proposition 9.1. -/
@[expose] public noncomputable section
namespace Tangential.ActionData
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PulseEnd

theorem endpoint {c : Cells} {g : Geometry} {F : ℝ → Field} {P : Line}
    (hc : ActionData c F P) (h : g.Admissible) : g.Endpoint c := by
  refine ⟨h.imax_pos hc,Geometry.Admissible.D_zero hc,h.end_criterion hc,
    fun I hi => (h.D_deriv hc hi).deriv,h.end_limit hc,derivative_limit h hc,?_⟩
  intro hp
  have hh (z : ℝ) (hz : g.J c z = g.Imax c) : 0 < coeff (g.J c) z := half_pos (hp z hz)
  obtain ⟨Y,hY⟩ := centers (h.J_smooth c) (h.imax_le hc) hh g.ell
  have hd : ∀ᶠ I in 𝓝[<] (g.Imax c), DifferentiableAt ℝ (g.D₀ c) I := by
    filter_upwards [Ioo_mem_nhdsLT (h.imax_pos hc)] with I hi
    exact (h.D_deriv hc (Ioo_subset_Ico_self hi)).differentiableAt
  have hpos := constant_pos h hc hY hh
  exact ⟨Y,hY,hpos,equivalents hpos hd (h.end_limit hc) (asymptotic h hc hY hh)⟩

end Tangential.ActionData
