module
public import Proofs.StressPath.Order

/-! Global analytic change of coordinates from minimum to stress.
The family is defined independently of any inverse for period. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u v H : ℝ} {W : Field} {T : ℝ}

namespace Cells
def invStress (c : Cells) (F : ℝ → Field) := Function.invFunOn (c.pathStress F) (Ioo 0 c.lineValue)
def lengthH (c : Cells) (F : ℝ → Field) (P : Line) (H : ℝ) := P (c.invStress F H)
def centerH (c : Cells) (F : ℝ → Field) (P : Line) (H : ℝ) := crestPath F P (c.invStress F H)
def actionH (c : Cells) (F : ℝ → Field) (P : Line) (H : ℝ) := pathAction F P (c.invStress F H)
end Cells

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma inv_left (hu : u ∈ Ioo 0 c.lineValue) : c.invStress F (c.pathStress F u) = u :=
  h.stress_bij.invOn_invFunOn.1 hu

lemma inv_mem (hH : H ∈ Ioo 0 c.HStar) : c.invStress F H ∈ Ioo 0 c.lineValue := by
  obtain ⟨u,hu,rfl⟩ := h.stress_bij.2.2 hH
  rwa [h.inv_left hu]

lemma inv_right (hH : H ∈ Ioo 0 c.HStar) : c.pathStress F (c.invStress F H) = H :=
  h.stress_bij.invOn_invFunOn.2 hH

lemma inv_analytic (hH : H ∈ Ioo 0 c.HStar) :
    AnalyticAt ℝ (c.invStress F) H ∧
      HasDerivAt (c.invStress F) (deriv (c.pathStress F) (c.invStress F H))⁻¹ H := by
  have hi := h.inv_mem hH
  obtain ⟨ha,_,hn,_⟩ := h.differentials hi
  obtain ⟨g,hg,he,hd,hr,_⟩ := analytic_line_inverse ha ha.differentiableAt.hasDerivAt
    (h.inv_right hH) hn
  have ht := hg.continuousAt.tendsto
  rw [he] at ht
  have hh : g =ᶠ[𝓝 H] c.invStress F := by
    filter_upwards [hr,ht.eventually (isOpen_Ioo.mem_nhds hi)] with x hx hi'
    exact (h.inv_left hi').symm.trans (congrArg _ hx)
  exact ⟨hg.congr hh,hd.congr_of_eventuallyEq hh.symm⟩

lemma length_analytic : AnalyticOnNhd ℝ (c.lengthH F P) (Ioo 0 c.HStar) :=
  fun _ hH => (h.analytic_period (h.inv_mem hH)).comp (h.inv_analytic hH).1

lemma action_analytic (hH : H ∈ Ioo 0 c.HStar) :
    AnalyticAt ℝ (c.actionH F P) H ∧
      HasDerivAt (c.actionH F P) (-c.lengthH F P H/tau) H := by
  obtain ⟨_,ha,hn,hd⟩ := h.differentials (h.inv_mem hH)
  have ht := h.inv_analytic hH
  refine ⟨ha.comp ht.1,?_⟩
  have hh := hd.comp H ht.2
  rw [mul_inv_cancel_right₀ hn] at hh
  exact hh

lemma waveH (hH : H ∈ Ioo 0 c.HStar) :
    Wave c.upper (c.centerH F P H) (c.lengthH F P H) ∧
    c.stress (c.centerH F P H) 0 = H :=
  ⟨h.wave (h.inv_mem hH),(h.stress_crest (h.inv_mem hH)).trans (h.inv_right hH)⟩

lemma all_waves (hw : Wave c.upper W T) :
    c.stress W 0 ∈ Ioo 0 c.HStar ∧ W = c.centerH F P (c.stress W 0) ∧
      T = c.lengthH F P (c.stress W 0) := by
  have hh := hw.cycle h.lines
  have hu := hh.mem_interval h.lines
  obtain ⟨he,he'⟩ := h.center hh
  have hs := h.stress_crest hu
  rw [he] at hs
  rw [hs,Cells.centerH,Cells.lengthH,h.inv_left hu]
  exact ⟨h.stress_bij.1 hu,he.symm,he'.symm⟩

lemma actionH_eq (hH : H ∈ Ioo 0 c.HStar) :
    sqMass (slab (c.lengthH F P H)) (dy (c.centerH F P H)) / tau = c.actionH F P H :=
  h.action_crest (h.inv_mem hH)

end ValleyPath
end Tangential
