module
public import Proofs.PhaseGraph.Fredholm

/-! The signed first sine mode pairs strictly positively with the angular derivative of a centered wave. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z : Pt} {j α θ s t T r : ℝ} {x y : H c.LStar} {W : Field}
open PhaseDisk

lemma first_half (hw : Wave c.upper W T) (s : ℝ) (ht : t ∈ Ioo 0 (T/2)) :
    0 < dy W (s,t) * (-sin (tau*t/T)) := by
  have htau := tau_pos
  have hT := hw.2.1
  have hp := ht.1
  have hπ : tau*t/T < π := by
    rw [div_lt_iff₀ hT,tau]
    nlinarith only [mul_lt_mul_of_pos_left ht.2 pi_pos]
  exact mul_pos_of_neg_of_neg (hw.2.2.2.2 s t ht)
    (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by positivity) hπ))

lemma sine (hw : Wave c.upper W T) (s : ℝ) (ht : t ∈ Ioo 0 T) :
    0 ≤ dy W (s,t) * (-sin (tau*t/T)) := by
  rcases lt_trichotomy t (T/2) with h|rfl|h
  · exact (first_half hw s ⟨ht.1,h⟩).le
  · rw [hw.dy_half]; simp
  have hd := hw.1.1.1.differentiable (by decide)
  have hh := first_half hw s (show T-t ∈ Ioo 0 (T/2) from ⟨sub_pos.mpr ht.2,by linarith⟩)
  have he : dy W (s,T-t) = -dy W (s,t) := by
    rw [sub_eq_neg_add]
    exact ((hw.2.2.1.dy hd).fiber s (-t)).trans (hw.2.2.2.1.odd hd s t)
  rw [he,show tau*(T-t)/T = 2*π - tau*t/T by
    rw [mul_sub,sub_div,mul_div_cancel_right₀ _ hw.2.1.ne']; rfl,
    sin_two_pi_sub,neg_neg] at hh
  simpa only [neg_mul,mul_neg] using hh.le

lemma sine_scale (hc : c.Lines) (hr : 0 < r) (he : r*T = c.LStar) (s t : ℝ) :
    c.harmonic (-1) (s,t) = c.φ s * (-sin (tau*(r⁻¹*t)/T) / c.normalizer) := by
  have hn : Angle.freq c.LStar (-1) = -c.kStar := by
    rw [← hc.freq_one]; simp [Angle.freq,neg_div]
  have ht : 0 < T := pos_of_mul_pos_right (he.symm ▸ hc.LStar_pos : 0 < r*T) hr.le
  have hv : c.kStar*t = tau*(r⁻¹*t)/T := by
    rw [← hc.freq_one,Angle.freq,← he,Int.cast_one]
    field_simp
  simp only [Cells.harmonic,tensor,Angle.q,Angle.raw,Angle.s,ite_eq_right
    (by decide : ¬ (0:ℤ) ≤ -1),hn,neg_mul,hv,sin_neg]
  simp [Cells.normalizer,Angle.scale]

end Tangential.PhaseGraph
