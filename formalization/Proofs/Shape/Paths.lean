module
public import Proofs.Shape.Maximum

/-! Recenter each profile at its maximum Gaussian signal before
comparing it to the definition of a wave. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {α : Type*} {l : Filter α} {c : Cells} {F : ℝ → Field} {P : Line} {u : ℝ}
  {v : α → ℝ} {p : Pt} {x : α → Pt} {W : Field} {T : ℝ}

def crestPath (F : ℝ → Field) (P : Line) (u : ℝ) := shift (F u) (P u/2)

def waveSet (c : Cells) (F : ℝ → Field) (P : Line) :=
  {u ∈ Ioo 0 c.lineValue | Wave c.upper (crestPath F P u) (P u)}

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma cycle (hu : u ∈ Ioo 0 c.lineValue) : Cycle c (crestPath F P u) (P u) :=
  (h.solution u hu).cycle h.lines

lemma center (hw : Cycle c W T) :
    crestPath F P (c.signal W (T/2)) = W ∧ P (c.signal W (T/2)) = T := by
  have he := h.reaches (hw.valley h.lines)
  rw [h.lines.signal_shift,zero_add] at he
  rw [crestPath,he.1,he.2,← shift_add,add_halves]
  exact ⟨hw.least.2.1,rfl⟩

lemma nonempty : (waveSet c F P).Nonempty := by
  obtain ⟨T,W,_,_,hw,_⟩ := h.lines.small_orbit one_pos
  have hh := hw.cycle h.lines
  refine ⟨_,hh.mem_interval h.lines,?_⟩
  rwa [(h.center hh).1,(h.center hh).2]

lemma centered_limit (hu : u ∈ Ioo 0 c.lineValue) (hv : Tendsto v l (𝓝 u))
    (j : ℕ) (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => (dy^[j] (crestPath F P (v i))) (x i)) l
      (𝓝 ((dy^[j] (crestPath F P u)) p)) := by
  have ht := ((h.analytic_period hu).continuousAt.tendsto.comp hv).div_const (2:ℝ)
  apply h.lines.isUpper.tangential_limit (G:=fun i => crestPath F P (v i))
    (h.cycle hu).cell ((hv.eventually (isOpen_Ioo.mem_nhds hu)).mono
      fun _ hi => (h.cycle hi).cell) _ j hx
  intro y q hy
  exact h.value_limit hu hv (hy.fst_nhds.prodMk_nhds (hy.snd_nhds.add ht))

lemma wave_closed (hu : u ∈ Ioo 0 c.lineValue) (hw : u ∈ closure (waveSet c F P)) :
    u ∈ waveSet c F P := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hw
  have hk := h.cycle hu
  refine ⟨hu,hk.cell,hk.least.1,hk.least.2.1,hk.even,h.lines.strict_half h.lines.rank_bounds
    hk.cell ⟨hk.least.1,hk.least.2.1⟩ hk.least.varies ?_⟩
  intro s z hz
  have hL := ((h.analytic_period hu).continuousAt.tendsto.comp ht).div_const (2:ℝ)
  apply le_of_tendsto (h.centered_limit hu ht 1 (tendsto_const_nhds (x:=(s,z))))
  filter_upwards [hL.eventually (lt_mem_nhds hz.2)] with i hi
  exact ((ha i).2.2.2.2.2 s z ⟨hz.1,hi⟩).le

end ValleyPath
end Tangential
