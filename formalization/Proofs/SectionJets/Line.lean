module
public import Proofs.SectionJets.StressLimit

/-! Small branch extraction for all sequences of phases approaching the lower line. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open GrowthGap Galerkin Galerkin.Frame SmallAxis
variable {c : Cells} {W R : ℕ → Field}

theorem at_line (hc : c.Planar) (hw : ∀ n, Base c (W n)) (hr : ∀ n, UnitFrame (W n) (R n))
    (z : ℕ → ℝ) (hl : Tendsto (fun n => c.stress (W n) 0) atTop (𝓝 c.HStar)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Converges (fun n => shift (R (a n)) (z (a n))) c.φ := by
  obtain ⟨b⟩ := frame hc.1 hc.1.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := hc.1.cubic_bound
  obtain ⟨d,hd⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hd.parameter
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  have ht : Tendsto (fun u => tau / c.lengthH F P u) (𝓝[<] c.HStar) (𝓝[<] c.kStar) := by
    have hl := hc.1.LStar_pos
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (tendsto_const_nhds (x:=tau)).div h.length_line hl.ne'
      rwa [show tau/c.LStar = c.kStar from (div_eq_iff hl.ne').mpr hc.1.critical_period.symm] at hh
    · filter_upwards [Ioo_mem_nhdsLT hc.1.hStar_pos] with u hu
      have hh := h.period_gt hu
      exact (div_lt_iff₀ (hl.trans hh)).mpr
        (hc.1.critical_period.symm.trans_lt (mul_lt_mul_of_pos_left hh hc.1.kStar_pos))
  let k n := tau / c.lengthH F P (c.stress (W n) 0)
  have hh : Tendsto (fun n => c.stress (W n) 0) atTop (𝓝[<] c.HStar) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n => ?_⟩
    have hb := ((hw n).range hc 0).2
    rwa [hc.1.stress_shift ((hw n).cell hc)] at hb
  have hk : Tendsto k atTop (𝓝[<] c.kStar) := ht.comp hh
  have he : ∀ᶠ n in atTop, Wave c.upper (W n) (tau/k n) := by
    filter_upwards [hl.eventually (lt_mem_nhds hc.1.hStar_pos)] with n hn
    change 0 < c.stress (W n) 0 at hn
    rcases hw n with he|⟨T,hw'⟩
    · rw [he,hc.1.pulse_stress _ (pulse hc)] at hn
      exact (lt_irrefl _ hn).elim
    unfold k
    rw [div_div_cancel₀ tau_pos.ne',← (h.all_waves hw').2.2]
    exact hw'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (hk.eventually
    ((hg.physical_family hd hc.1.rank_bounds hb).and (hg.family_solutions hd hb))))
  let j (i : ℕ) := N+i
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_left h N
  have hx (i) := hN (j i) (Nat.le_add_right ..)
  have heq i := h.wave_unique (hx i).1 (hx i).2.1.1
  have ha (i) : amp c β (k (j i)) ≠ 0 := (mul_pos hc.1.normalizer_pos (hx i).2.2.2.1).ne'
  obtain ⟨a,hs,hj'⟩ := branch_jets (z ∘ j) hg hb (hk.comp hj.tendsto_atTop) heq ha
    (fun n => (hw (j n)).cell hc) (fun n => hr (j n))
  exact ⟨j ∘ a,hj.comp hs,hj'⟩

end Tangential.SectionJets
