module
public import Proofs.Long.Injective

/-! A maximum of a normalized field away from the strip ends forces
the chord coefficient to be nonpositive. All such points stay in
one compact set as the periods diverge. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology
variable {c : Cells}

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

lemma compact_chord :
    ∃ K : Set Pt, IsCompact K ∧ ∀ᶠ T in atTop, ∀ W Y, WaveEnd c T W → WaveEnd c T Y →
      ∀ x ∈ window T, chord c W Y x ≤ 0 → x ∈ K := by
  obtain ⟨B,_,hB⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,b,_,hb,hc'⟩ := hc.end_estimate hq
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (hc.isUpper.pos 0)))
  refine ⟨Icc (-B) B ×ˢ Icc (-(R/b)) (R/b),isCompact_Icc.prod isCompact_Icc,?_⟩
  filter_upwards [hc'] with T h W Y hw hy x hx he
  have hw' := hw.cell hq
  have hy' := hy.cell hq
  change 2*c.upper x.1-W x-Y x ≤ 0 at he
  have h1 : |x.1| ≤ B := by
    linarith only [hc.isUpper.above x.1,he,(hw'.bound x).trans (hB _ hw'),
      (hy'.bound x).trans (hB _ hy')]
  have h2 : |x.2| < R/b := by
    apply lt_div_iff₀ hb |>.mpr
    by_contra! h2
    have h3 : C * Real.exp (-b*|x.2|) < c.upper 0 := by
      rw [neg_mul,mul_comm b]
      exact hR _ h2
    linarith only [he,h3,hc.isUpper.minimum x.1,(le_abs_self _).trans (h W hw _ hx),
      (le_abs_self _).trans (h Y hy _ hx)]
  exact ⟨abs_le.mp h1,abs_le.mp h2.le⟩

theorem exclude_center :
    ∀ᶠ T in atTop, ∀ W Y D, ChordField c T W Y D → Uniform (window T) D 1 →
      ∀ x ∈ window T, chord c W Y x ≤ 0 → D x ≠ 1 := by
  obtain ⟨K,hK,hk⟩ := hc.compact_chord hq
  by_contra hn
  obtain ⟨T,ht,h⟩ := frequently_iff_seq_forall.mp ((not_eventually.mp hn).and_eventually hk)
  have h' (n) : ∃ W Y D, ChordField c (T n) W Y D ∧ Uniform (window (T n)) D 1 ∧
      ∃ x ∈ K, D x = 1 := by
    obtain ⟨hn,hk⟩ := h n
    push Not at hn
    obtain ⟨W,Y,D,hd,hu,x,hx,he,he'⟩ := hn
    exact ⟨W,Y,D,hd,hu,x,hk W Y hd.left hd.right x hx he,he'⟩
  choose W Y D hd hu x hx h1 using h'
  obtain ⟨q,_,b,hb,hq'⟩ := hK.tendsto_subseq hx
  obtain ⟨φ,f,hφ,hf,hl⟩ := ChordField.extract hc hq (T:=T ∘ b) (D:=D ∘ b)
    (W:=W ∘ b) (Y:=Y ∘ b) (ht.comp hb.tendsto_atTop) (fun n => hd _) (fun n => hu _)
  have hh := ChordField.limit hc hq (T:=T ∘ b ∘ φ) (D:=D ∘ b ∘ φ)
    (W:=W ∘ b ∘ φ) (Y:=Y ∘ b ∘ φ)
    (ht.comp (hb.tendsto_atTop.comp hφ.tendsto_atTop)) (fun n => hd _) (fun n => hu _) hf
    (fun p => hl p (fun _ => p) tendsto_const_nhds)
  have h0 := hc.pulse_even_zero hq hh.1 hh.2.1 hh.2.2
  have hh' := hl q _ (hq'.comp hφ.tendsto_atTop)
  have hq1 : f q = 1 := tendsto_nhds_unique hh'
    (tendsto_const_nhds.congr fun n => (h1 (b (φ n))).symm)
  rw [h0,Pi.zero_apply] at hq1
  exact zero_ne_one hq1

end Cells.Lines
end Tangential
