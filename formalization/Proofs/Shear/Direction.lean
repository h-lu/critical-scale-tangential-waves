module
public import Proofs.Shear.Patch

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S O : Set Pt} {z p : Pt} {c : Shear} {f u : Field}

lemma gradient_apply (hf : DifferentiableAt ℝ f z) (v : Pt) :
    fderiv ℝ f z v = dot2 (grad f z) v := by
  simp only [grad,dot2,dx_eq hf,dy_eq hf]
  have he : v.1 • ((1,0):Pt) + v.2 • ((0,1):Pt) = v := by ext <;> simp
  conv_lhs => rw [← he,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,mul_comm]

lemma defining_zero (hS : IsOpen S) (h : Defines S z f) :
    ∀ᶠ w in 𝓝 z, w ∈ frontier S → f w = 0 := by
  obtain ⟨_,_,U,ho,hz,hf,he⟩ := h
  filter_upwards [ho.mem_nhds hz] with w hw ht
  have hc := (hf.contDiffAt (ho.mem_nhds hw)).continuousAt
  apply le_antisymm
  · by_contra! hp
    obtain ⟨v,hv,hv',hh⟩ := ((mem_closure_iff_frequently.mp ht.1).and_eventually
      ((show ∀ᶠ v in 𝓝 w, v ∈ U from ho.mem_nhds hw).and
        (hc.eventually (lt_mem_nhds hp)))).exists
    exact ((he v hv').mp hv).not_ge (le_of_lt hh)
  exact not_lt.mp fun hn => ht.2 (hS.interior_eq.symm ▸ (he _ hw).mpr hn)

namespace Patch
variable (h : Patch S c O)
include h

lemma trace_zero (hS : IsOpen S) (hp : p ∈ O) (hz : p.2 = 0)
    (hf : Defines S (c.φ p) f) : dx (f ∘ c.φ) p = 0 := by
  have he : (fun t => f (c.φ (t,p.2))) =ᶠ[𝓝 p.1] fun _ => 0 := by
    have ht : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht (h.opened.mem_nhds hp),
      (c.φ.continuous.continuousAt.tendsto.comp ht).eventually (defining_zero hS hf)]
      with t ht hh
    exact hh (h.wall_point ht hz)
  exact he.deriv_eq.trans (deriv_const ..)

lemma direction (hS : IsOpen S) (hp : p ∈ O) (hz : p.2 = 0)
    (hf : Defines S (c.φ p) f) :
    ∃ r : ℝ, grad f (c.φ p) = r • fderiv ℝ c.φ p (-c.a p,1+(c.a p)^2) := by
  have he := h.trace_zero hS hp hz hf
  obtain ⟨_,_,U,ho,hm,hs,_⟩ := hf
  have hd := (hs.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  rw [c.x_pull hd,gradient_apply hd,gradient_apply hd,← c.axes.coord₁,
    ← c.axes.coord₂] at he
  refine ⟨(c.axes.rot.symm (grad f (c.φ p))).2,?_⟩
  apply c.axes.rot.symm.injective
  rw [c.direct_d,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  ext <;> simp <;> nlinarith

lemma neumann (hS : IsOpen S) (hp : p ∈ O) (ht : c.φ p ∈ frontier S)
    (hu : DifferentiableWithinAt ℝ u (closure S) (c.φ p))
    (hn : fderivWithin ℝ (u ∘ c.φ) (Flat.rim O) p (-c.a p,1+(c.a p)^2) = 0)
    (hf : Defines S (c.φ p) f) :
    fderivWithin ℝ u (closure S) (c.φ p) ((mag (grad f (c.φ p)))⁻¹ • grad f (c.φ p)) = 0 := by
  have hh := hu.hasFDerivWithinAt.comp p
    (c.direct.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt h.rim_map
  have hm : p ∈ Flat.rim O := ⟨(h.edge p hp).mp ht.1,hp⟩
  rw [hh.fderivWithin (Flat.unique_rim h.opened _ hm),ContinuousLinearMap.comp_apply] at hn
  obtain ⟨r,hr⟩ := h.direction hS hp (h.zero_coord hS hp ht) hf
  rw [map_smul,hr,map_smul,hn,smul_zero,smul_zero]

end Patch

end Tangential.Wall
