module
public import Proofs.Action.Derivative

/-! On the full open interval, stress is a local analytic coordinate
and the action derivative in that coordinate equals minus period over tau. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter Set
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u : ℝ} {W : Field} {T : ℝ}

def Cells.pathStress (c : Cells) (F : ℝ → Field) (t : ℝ) := c.stress (F t) 0
def pathAction (F : ℝ → Field) (P : Line) (t : ℝ) := sqMass (slab (P t)) (dy (F t)) / tau

lemma Cells.Lines.stress_shift (hc : c.Lines) (hw : PositiveCell c.upper W) (a : ℝ) :
    c.stress (shift W a) 0 = c.stress W 0 := by
  have hd := hw.1.1.differentiable (by decide)
  rw [← hc.stress_constant W hw a]
  simp only [stress,dx_shift,dy_shift hd,shift,zero_add]

lemma Core.mass_rotate (hw : Core T W) (ht : 0 < T) (a : ℝ) :
    sqMass (slab T) (dy (shift W a)) = sqMass (slab T) (dy W) := by
  rw [dy_shift hw.diff]
  change sqMass (region (some T)) _ = sqMass (region (some T)) _
  rw [← pair_self,← pair_self]
  exact pair_rotate ⟨ht,hw.second.period⟩ hw.second.period hw.second.l2 hw.second.l2 a

namespace ValleyPath
variable (h : ValleyPath c F P) (hu : u ∈ Ioo 0 c.lineValue)
include h hu

lemma stress_crest : c.stress (crestPath F P u) 0 = c.pathStress F u :=
  h.lines.stress_shift (h.solution _ hu).cell _

lemma action_crest : sqMass (slab (P u)) (dy (crestPath F P u)) / tau = pathAction F P u := by
  have hv := h.solution _ hu
  rw [crestPath,(hv.cell.core h.lines.isUpper hv.least.2.1).mass_rotate hv.least.1]
  rfl

lemma stress_pos : 0 < c.pathStress F u :=
  (h.lines.wave_stress (h.wave hu)).trans_eq (h.stress_crest hu)

theorem differentials : AnalyticAt ℝ (c.pathStress F) u ∧ AnalyticAt ℝ (pathAction F P) u ∧
    deriv (c.pathStress F) u ≠ 0 ∧
    HasDerivAt (pathAction F P) (-(P u)/tau*deriv (c.pathStress F) u) u := by
  obtain ⟨b⟩ := frame h.lines (h.solution _ hu).least.1
  obtain ⟨g,hg,ha,_,he⟩ := h.chart hu b
  have hh := hg.root
  have hd := hg.derivatives
  rw [h.coordinate u hu] at hh hd
  have hs : ∀ᶠ v in 𝓝 u, c.pathStress F v = b.stressRead (g v) ∧
      pathAction F P v = b.actionRead (g v) := by
    filter_upwards [hh,he,isOpen_Ioo.mem_nhds hu] with v hv hv' hi
    have hw := (h.solution _ hi).cell
    rw [hv'.2.1] at hw
    rw [Cells.pathStress,pathAction,hv'.2.1,hv'.2.2]
    exact b.read_physical hv'.1 ((b.axisEq_iff _ _ _).mp hv).2.2 hw
  obtain ⟨m,hm,hdm,hdj⟩ := hd
  have hds := hdm.congr_of_eventuallyEq (hs.mono fun _ hv => hv.1)
  have hdj' := hdj.congr_of_eventuallyEq (hs.mono fun _ hv => hv.2)
  rw [hds.deriv]
  exact ⟨((b.stressRead_analytic _).comp ha).congr (hs.mono fun _ hv => hv.1.symm),
    ((b.actionRead_analytic _).comp ha).congr (hs.mono fun _ hv => hv.2.symm),hm,hdj'⟩

end ValleyPath
end Tangential
