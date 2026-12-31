module
public import Proofs.ModeGaussian.Tail

/-! Convergence to the unit Gaussian and vanishing of the tangential derivative in cell coordinates. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

lemma limit (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ) (he : ρ = g.b c y)
    (hξ : GaussianCutoff ξ) :
    Follows (tests g c ξ ρ H Y) (liftLine eGauss) := by
  intro p Q hq
  have hs := hq.fst_nhds.const_mul ρ⁻¹
  have hl := line_limit d ρ hq.snd_nhds
  have hb := ((regular d.geo c).smooth.continuous.tendsto _).comp hl
  have ht := (Rank.e_cont.tendsto _).comp (hb.mul hs)
  have hz := hξ.1.continuous.tendsto _ |>.comp (d.zero.sqrt.mul hs)
  rw [sqrt_zero,zero_mul,hξ.2.2.2.self_of_nhds] at hz
  rw [← he,mul_inv_cancel_left₀ hρ.ne'] at ht
  simpa only [one_mul] using! hz.mul ht

lemma tangent_limit (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ) (he : ρ = g.b c y)
    (hξ : GaussianCutoff ξ) :
    Follows (fun n => dy (tests g c ξ ρ H Y n)) (dy (liftLine eGauss)) := by
  intro p Q hq
  have ht := limit d hρ he hξ p Q hq
  have hl := line_limit d ρ hq.snd_nhds
  have hs := (regular d.geo c).smooth
  have hb := (hs.continuous.tendsto _).comp hl
  have hd := ((hs.continuous_deriv (by simp)).tendsto _).comp hl
  have hw := d.zero.mul ((hq.fst_nhds.const_mul ρ⁻¹).pow 2)
  have hv := (((((hb.const_mul (-(6/5))).mul hd).div_const ρ).mul hw).mul ht)
  simp only [zero_mul,mul_zero] at hv
  rw [dy_line]
  exact hv.congr fun n => (tangent d.geo _ _ _ _ _ _).symm

theorem edge (d : TubeLimit.Center g H Y y) (hc : c.Lines)
    (hρ : 0 < ρ) (he : ρ = g.b c y) (hξ : GaussianCutoff ξ) :
    Edge ρ H (tests g c ξ ρ H Y) (liftLine eGauss) := by
  have hs (n) := smooth_test d.geo hξ c ρ (H n) (Y n)
  have hk (n) := cut hξ (d.pos n) g c ρ (Y n)
  refine ⟨⟨hs,hk,fall d.geo hc hρ hξ H Y,limit d hρ he hξ,Rank.e_decay.1⟩,
    ⟨fun n => dy_smooth (hs n),fun n => (hk n).tangent,tangent_fall d.geo hc hρ hξ d.pos Y,
      tangent_limit d hρ he hξ,?_⟩,(contDiff_line smooth).of_le (by simp)⟩
  rw [dy_line]
  exact continuous_const

end Tangential.ModeGaussian
