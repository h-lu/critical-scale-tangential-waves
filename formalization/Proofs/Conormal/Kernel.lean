module
public import Proofs.Conormal.Plane

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {c : Cells} {W : Field} {v : Jet}

lemma pulse_zero (hc : c.Planar) (hw : Pulse c.upper W) (h0 : Centered W)
    (hv : StripTest H v) (he : Homogeneous H (c.U W) v) :
    v.1 =ᵐ[volume.restrict H] 0 := by
  have hp := hc.2.2.2.1
  have hs : EvenZ W := by
    rw [(hp.2.1 W).mp ⟨hw,h0⟩]
    exact hp.2.2.1
  have hu : EvenZ (c.U W) := by
    intro s t; simp only [Cells.U,Pi.sub_apply,liftLine,hs s t]
  have hm := (hc.1.matched_iff W).mpr (.inr hw.1)
  obtain ⟨f,hf,ha⟩ := plane_kernel hc.1 hw.1 (even_form hv) (reflect_plane hv hm hu he)
  have hk := (hp.2.2.2.2.2 W hw).2.2.2
  obtain ⟨r,rfl⟩ := (hk f).mp hf
  have hr := (preserved 0).quasiMeasurePreserving.ae_eq_comp ha
  filter_upwards [H_mem,ae_restrict_of_ae ha,ae_restrict_of_ae hr] with p h h₁ h₂
  have hd := hs.odd (hw.1.1.1.differentiable (by decide))
  simp only [Function.comp_apply,even,side_pos _ _ h,side_neg _ _ h,one_mul,Pi.smul_apply,
    smul_eq_mul] at h₁ h₂
  rw [R,zero_sub,hd,mul_neg] at h₂
  rw [Pi.zero_apply]; linarith only [h₁,h₂]

theorem convex_kernel (hc : c.Planar) : c.ConvexKernel := by
  intro W t ht S v hv _ hc' hd
  obtain ⟨d,hd⟩ := hd
  rcases ht with ⟨rfl,hw,h0⟩|⟨T,hw,rfl⟩
  · exact pulse_zero hc hw h0 hv (fun φ ht => hd φ ht.reg ht.comp)
  exact wave_zero (l:=T/2) hc (by rwa [mul_div_cancel₀ _ two_ne_zero]) hv hc' d hd

lemma pulse_kernel (hc : c.Planar) (hw : Pulse c.upper W) :
    ∀ v, CellKernel none (c.U W) v ↔ ∃ a : ℝ, v = a • dy W :=
  (hc.2.2.2.1.2.2.2.2.2 W hw).2.2.2

end Tangential.Conormal
