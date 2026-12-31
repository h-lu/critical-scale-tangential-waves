module
public import Proofs.Period.Reach

/-! Use a bounded continuous representative in the fixed angle,
so the distance to a comparison path varies continuously. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {H : ℝ}

def Cells.frequencyH (c : Cells) (F : ℝ → Field) (P : Line) : Line :=
  fun t => tau / c.lengthH F P t

def Galerkin.Frame.waveAt (b : Frame c tau) (F : ℝ → Field) (P : Line) (H : ℝ) : SupField :=
  b.B (b.source (cycleAngle F P (c.invStress F H)))

namespace ValleyPath
variable (h : ValleyPath c F P) (b : Frame c tau)
include h

lemma frequency_pos (ht : H ∈ Ioo 0 c.HStar) : 0 < c.frequencyH F P H :=
  div_pos tau_pos (h.waveH ht).1.2.1

lemma frequency_length (ht : H ∈ Ioo 0 c.HStar) : tau / c.frequencyH F P H = c.lengthH F P H := by
  have hp := (h.waveH ht).1.2.1
  unfold Cells.frequencyH
  have htau := tau_pos
  field_simp

lemma frequency_zero : Tendsto (c.frequencyH F P) (𝓝[>] 0) (𝓝 0) :=
  h.length_zero.const_div_atTop _

lemma frequency_analytic : AnalyticOnNhd ℝ (c.frequencyH F P) (Ioo 0 c.HStar) :=
  fun t ht => (analyticAt_const (v:=tau)).div (h.length_analytic t ht) (h.waveH ht).1.2.1.ne'

lemma frequency_deriv (ht : H ∈ Ioo 0 c.HStar) :
    deriv (c.frequencyH F P) H = -tau * deriv (c.lengthH F P) H / (c.lengthH F P H)^2 := by
  have hd := ((hasDerivAt_const H tau).div (h.length_analytic H ht).differentiableAt.hasDerivAt
    (h.waveH ht).1.2.1.ne').deriv
  rw [zero_mul,zero_sub,← neg_mul] at hd
  exact hd

lemma period_sign (ht : H ∈ Ioo 0 c.HStar) :
    0 < deriv (c.frequencyH F P) H ↔ deriv (c.lengthH F P) H < 0 := by
  rw [h.frequency_deriv ht,div_pos_iff_of_pos_right (sq_pos_of_pos (h.waveH ht).1.2.1),
    neg_mul,neg_pos]
  exact ⟨fun he => neg_of_mul_neg_right he tau_pos.le,mul_neg_of_pos_of_neg tau_pos⟩

lemma wave_cont : ContinuousOn (b.waveAt F P) (Ioo 0 c.HStar) := by
  have ha : AnalyticOnNhd ℝ (fun t => b.source (cycleAngle F P (c.invStress F t)))
      (Ioo 0 c.HStar) := fun t ht => (h.angle_analytic (h.inv_mem ht) b).comp (h.inv_analytic ht).1
  exact b.B.continuous.comp_continuousOn ha.continuousOn

lemma wave_val (ht : H ∈ Ioo 0 c.HStar) :
    (b.waveAt F P H : Field) = cycleAngle F P (c.invStress F H) := by
  rw [Frame.waveAt,b.source_of_core (h.angle_core (h.inv_mem ht)),b.B_val]

lemma stretch_wave (ht : H ∈ Ioo 0 c.HStar) :
    stretch (c.frequencyH F P H) (b.waveAt F P H) = c.centerH F P H := by
  rw [h.wave_val b ht,cycleAngle,stretch_comp]
  change stretch (c.lengthH F P H/tau * (tau / c.lengthH F P H)) _ = _
  have hp := (h.waveH ht).1.2.1
  rw [div_mul_div_cancel₀ tau_pos.ne',div_self hp.ne',stretch_one]
  rfl

lemma distance (ht : H ∈ Ioo 0 c.HStar) (U : SupField) (r : ℝ) (hr : 0 ≤ r) :
    dist (b.waveAt F P H) U ≤ r ↔
      Uniform univ (c.centerH F P H - stretch (c.frequencyH F P H) U) r := by
  rw [← h.stretch_wave b ht,BoundedContinuousFunction.dist_le hr]
  constructor
  · intro hd x _
    have hh := hd (stretchPt (c.frequencyH F P H) x)
    rw [Real.dist_eq] at hh
    exact hh
  intro he x
  have hh := he (x.1,(c.frequencyH F P H)⁻¹*x.2) trivial
  rw [Pi.sub_apply,stretch_apply,stretch_apply,mul_inv_cancel_left₀ (h.frequency_pos ht).ne'] at hh
  rwa [Real.dist_eq]

end ValleyPath
end Tangential
