module
public import Proofs.PhaseGraph.Sine

/-! A fixed phase functional on the disk with nonzero pairing against the kernel. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z : Pt} {j α θ s t T r : ℝ} {x y : H c.LStar} {W : Field}
open PhaseDisk

lemma pair_nonzero (hc : c.Lines) (hr : 0 < r) (he : r*T = c.LStar)
    (hw : Wave c.upper W T) :
    pair (some c.LStar) (dy (stretch r⁻¹ W)) (c.harmonic (-1)) ≠ 0 := by
  have hd := (hw.1.core hc.isUpper hw.2.2.1).stretch (back hr he)
  have hk := hc.harmonic_core (-1)
  let f := fun p => dy (stretch r⁻¹ W) p * c.harmonic (-1) p
  have heq (s t : ℝ) :
      f (s,t) = dy W (s,r⁻¹*t) * (-sin (tau*(r⁻¹*t)/T)) * (r⁻¹*c.φ s/c.normalizer) := by
    simp only [f,dy_stretch,Pi.smul_apply,smul_eq_mul,stretch_apply,sine_scale hc hr he]
    ring
  have hp (s : ℝ) := div_pos (mul_pos (inv_pos.mpr hr) (hc.lower_mode.2.2 s)) hc.normalizer_pos
  have hn : ∀ᵐ p ∂volume.restrict (region (some c.LStar)), 0 ≤ f p := by
    filter_upwards [ae_restrict_mem (region_meas _)] with p h
    change p.2 ∈ Ioo 0 c.LStar at h
    have ht : r⁻¹*p.2 ∈ Ioo 0 T := by
      rw [← back hr he]
      exact ⟨mul_pos (inv_pos.mpr hr) h.1,mul_lt_mul_of_pos_left h.2 (inv_pos.mpr hr)⟩
    change 0 ≤ f (p.1,p.2)
    rw [heq]
    exact mul_nonneg (sine hw _ ht) (hp _).le
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hd.second.l2.integrable_mul hk.l2)).mp h
  have hf : Continuous f := hd.second.smooth.continuous.mul hk.smooth.continuous
  have hu := Measure.eqOn_of_ae_eq hz hf.continuousOn continuous_zero.continuousOn
    (by rw [(region_open _).interior_eq]; exact subset_closure)
  have hT := hc.LStar_pos
  have ht : r⁻¹*(c.LStar/4) ∈ Ioo 0 (T/2) := by
    rw [← back hr he]
    constructor
    · positivity
    · linarith [mul_pos (inv_pos.mpr hr) hT]
  have hv : 0 < f (0,c.LStar/4) := by
    rw [heq]
    exact mul_pos (first_half hw _ ht) (hp _)
  exact hv.ne' (hu (show ((0,c.LStar/4):Pt) ∈ region (some c.LStar) from
    ⟨by dsimp; positivity,by dsimp; linarith⟩))

end Tangential.PhaseGraph
