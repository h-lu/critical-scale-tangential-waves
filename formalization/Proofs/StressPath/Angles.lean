module
public import Proofs.StressPath.Rescale

/-! The centered solution in a fixed angular variable has an analytic
graph representative in the seven components of the challenge. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter Set Switching.Low
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u v : ℝ} {W : Field} {T r : ℝ}

def cycleAngle (F : ℝ → Field) (P : Line) (u : ℝ) :=
  stretch (P u/tau) (crestPath F P u)

lemma axis_dilation (W : Field) (hr : 0 < r) (T : ℝ) :
    stretch (T/r/tau) (shift (stretch r W) (T/r/2)) =
      stretch (T/tau) (shift W (T/2)) := by
  ext p
  simp only [stretch_apply,shift]
  congr 2
  field_simp

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma angle_core (hu : u ∈ Ioo 0 c.lineValue) : Core tau (cycleAngle F P u) :=
  ((h.cycle hu).cell.core h.lines.isUpper (h.cycle hu).least.2.1).stretch
    (div_mul_cancel₀ _ tau_pos.ne')

lemma angle_analytic (hu : u ∈ Ioo 0 c.lineValue) (d : Frame c tau) :
    AnalyticAt ℝ (fun v => d.source (cycleAngle F P v)) u := by
  obtain ⟨b⟩ := frame h.lines (h.solution _ hu).least.1
  obtain ⟨g,hg,ha,_,he⟩ := h.chart hu b
  have hh := hg.root
  rw [h.coordinate u hu] at hh
  have ht := div_pos b.pos tau_pos
  have hl : P u/tau * tau = P u := div_mul_cancel₀ _ tau_pos.ne'
  have hx : AnalyticAt ℝ (fun v => (g v).2) u := (analytic_snd _).comp ha
  have hy := ((b.act (.rotate (P u/2))).analyticAt _).comp hx
  refine ((b.periodMap d hl).analyticAt _ |>.comp hy).congr ?_
  filter_upwards [he,hh] with v hv hh'
  have hc := b.solution_core hv.1 (mul_div_cancel₀ (P u) hv.1.ne') ((b.axisEq_iff _ _ _).mp hh').2.2
  simp only [Function.comp_apply,cycleAngle,crestPath,hv.2.1,hv.2.2,Frame.orbitAt,
    axis_dilation _ hv.1,b.source_rescale d ht hl hc]

lemma analytic_angles :
    AnalyticProfiles (fun H => angleChange (c.centerH F P H) (c.lengthH F P H)) (Ioo 0 c.HStar) := by
  have he : (fun H => angleChange (c.centerH F P H) (c.lengthH F P H)) =
      fun H => cycleAngle F P (c.invStress F H) := by
    ext H p
    simp only [Cells.centerH,Cells.lengthH,angleChange,cycleAngle,stretch_apply]
    congr 2
    ring
  rw [he]
  obtain ⟨d⟩ := frame h.lines tau_pos
  exact analytic_profiles d (fun _ hH => h.angle_core (h.inv_mem hH))
    (fun _ hH => (h.angle_analytic (h.inv_mem hH) d).comp (h.inv_analytic hH).1)

end ValleyPath
end Tangential
