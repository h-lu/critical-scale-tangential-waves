module
public import Proofs.SmallAxis.Sequence

/-! The derivative of the moving direction tends to zero uniformly as stress approaches its upper endpoint. -/
@[expose] public noncomputable section
namespace Tangential.SmallAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates GrowingFlux
open Galerkin Galerkin.Frame

variable {c : Cells} {b : Galerkin.Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ ε : ℝ}

lemma branch (hg : b.Branch g) (h : b.Law g d γ) (hb : Parameter c d γ β) (hε : 0 < ε) :
    ∀ᶠ k in 𝓝[<] c.kStar, ∀ W, Wave c.upper W (tau/k) →
      ∀ R, UnitFrame W R → ∀ z, size (dy R) z < ε := by
  have hc := b.lines
  obtain ⟨F,P,hp⟩ := hc.valley_path
  by_contra! hn
  obtain ⟨k,hk,hh⟩ := frequently_iff_seq_forall.mp (hn.and_eventually
    ((hg.physical_family h hc.rank_bounds hb).and (hg.family_solutions h hb)))
  choose W hw R hr z hz using fun i => (hh i).1
  have he (i) : W i = stretch (k i) (b.family g β (k i)) :=
    hp.wave_unique (hw i) (hh i).2.1.1
  have ha (i) : amp c β (k i) ≠ 0 := (mul_pos hc.normalizer_pos (hh i).2.2.2.1).ne'
  obtain ⟨a,_,hd⟩ := limits z hg hb hk he ha (fun i => (hw i).1) hr
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  have hm := at_shift ((hr (a i)).smooth.differentiable (by simp)) c.φ (z (a i))
  exact (hz (a i)).not_gt (hm.2.symm.trans_lt hi)

theorem uniform (hc : c.Lines) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {W T}, Wave c.upper W T → c.HStar-δ < c.stress W 0 →
      ∀ R, UnitFrame W R → ∀ z, size (dy R) z < ε := by
  obtain ⟨b⟩ := frame hc hc.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := hc.cubic_bound
  obtain ⟨d,hd⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hd.parameter
  obtain ⟨F,P,h⟩ := hc.valley_path
  have ht : Tendsto (fun u => tau / c.lengthH F P u) (𝓝[<] c.HStar) (𝓝[<] c.kStar) := by
    have hl := hc.LStar_pos
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (tendsto_const_nhds (x:=tau)).div h.length_line hl.ne'
      rwa [show tau/c.LStar = c.kStar from (div_eq_iff hl.ne').mpr hc.critical_period.symm] at hh
    · filter_upwards [Ioo_mem_nhdsLT hc.hStar_pos] with u hu
      have hh := h.period_gt hu
      exact (div_lt_iff₀ (hl.trans hh)).mpr
        (hc.critical_period.symm.trans_lt (mul_lt_mul_of_pos_left hh hc.kStar_pos))
  obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (ht.eventually (branch hg hd hb hε))
  refine ⟨c.HStar-a,sub_pos.mpr ha,fun {W T} hw hu => ?_⟩
  obtain ⟨hi,_,he⟩ := h.all_waves hw
  have hz := hh (show c.stress W 0 ∈ Ioo a c.HStar from ⟨by linarith,hi.2⟩)
  change ∀ w, Wave c.upper w (tau/(tau / c.lengthH F P (c.stress W 0))) →
    ∀ R, UnitFrame w R → ∀ z, size (dy R) z < ε at hz
  rw [← he,div_div_cancel₀ tau_pos.ne'] at hz
  exact hz W hw

end Tangential.SmallAxis

