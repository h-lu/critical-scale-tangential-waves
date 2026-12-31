module
public import Proofs.Shape.Paths

/-! The pointwise wave condition is open on the interval of Gaussian
minima. A positive maximum cannot escape normally, and the endpoint
Hopf inequalities exclude convergence to either symmetry axis. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u : ℝ} {W : Field} {T : ℝ}

lemma Wave.no_flat (hw : Wave c.upper W T) (hc : c.Lines)
    (p : Pt) (hp : p.2 ∈ Icc 0 (T/2)) (hd : 0 ≤ dy W p) (he : dy (dy W) p = 0) : False := by
  rcases p with ⟨s,z⟩
  change z ∈ Icc 0 (T/2) at hp
  rcases hp.1.eq_or_lt with h0|h0
  · subst z
    have h : WaveOrPulse c.upper W := .inl ⟨T,hw⟩
    exact (neg_pos.mp (h.crest_pos hc.isUpper s)).ne he
  rcases hp.2.eq_or_lt with ht|ht
  · subst z
    exact (hw.trough_pos hc.isUpper s).ne' he
  exact (hw.2.2.2.2 s z ⟨h0,ht⟩).not_ge hd

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma wave_open : IsOpen (waveSet c F P) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu,hw⟩
  by_contra hn
  have hh : u ∈ closure (Ioo 0 c.lineValue \ waveSet c F P) := by
    rw [mem_closure_iff_frequently]
    intro he
    apply hn
    filter_upwards [isOpen_Ioo.mem_nhds hu,he] with x hx hx'
    exact by_contra fun hn => hx' ⟨hx,hn⟩
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hh
  obtain ⟨B,_,hb⟩ := h.lines.isUpper.amplitude_cap
  have hf (n : ℕ) := (h.cycle (ha n).1).axis.failure h.lines (B:=B)
    (fun p => ((h.cycle (ha n).1).cell.2.1.le_sup p).trans (hb _ (h.cycle (ha n).1).cell))
    (fun he => (ha n).2 ⟨(ha n).1,he⟩)
  choose x hx hz hd he using hf
  have hL := ((h.analytic_period hu).continuousAt.tendsto.comp ht).div_const (2:ℝ)
  have hk : ∀ᶠ n in atTop, x n ∈ Icc (-B) B ×ˢ Icc 0 (P u/2+1) := by
    filter_upwards [hL.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact ⟨hx n,(hz n).1.le,((hz n).2.trans hn).le⟩
  obtain ⟨p,hp,φ,hφ,hp'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hk.frequently
  have hφ' := ht.comp hφ.tendsto_atTop
  have hpT := le_of_tendsto_of_tendsto' hp'.snd_nhds (hL.comp hφ.tendsto_atTop)
    (fun n => (hz _).2.le)
  have hd' : 0 ≤ dy (crestPath F P u) p :=
    ge_of_tendsto' (h.centered_limit hu hφ' 1 hp') (fun n => (hd _).le)
  have he' : dy (dy (crestPath F P u)) p = 0 :=
    tendsto_nhds_unique (h.centered_limit hu hφ' 2 hp')
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he _).symm))
  exact hw.no_flat h.lines p ⟨hp.2.1,hpT⟩ hd' he'

theorem wave (hu : u ∈ Ioo 0 c.lineValue) : Wave c.upper (crestPath F P u) (P u) := by
  obtain ⟨t,ht⟩ := h.nonempty
  have hi : Ioo 0 c.lineValue ⊆ waveSet c F P :=
    isPreconnected_Ioo.subset_of_closure_inter_subset h.wave_open ⟨_,ht.1,ht⟩
      (fun _ hx => h.wave_closed hx.2 hx.1)
  exact (hi hu).2

end ValleyPath

theorem Cycle.wave (h : Cycle c W T) (hc : c.Lines) : Wave c.upper W T := by
  obtain ⟨F,P,hp⟩ := hc.valley_path
  have hw := hp.wave (h.mem_interval hc)
  rwa [(hp.center h).1,(hp.center h).2] at hw

end Tangential
