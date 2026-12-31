module
public import Proofs.Long.Barrier

/-! One estimate applies to the centered pulse and to every sufficiently
long centered wave. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {W : Field} {R T : ℝ}

def WaveEnd (c : Cells) (T : ℝ) (W : Field) := Wave c.upper W T ∨ W = c.Q

lemma WaveEnd.cell (h : WaveEnd c T W) (hq : c.PulseStatement) : PositiveCell c.upper W := by
  rcases h with hw|rfl
  · exact hw.1
  exact ((hq.2.1 _).mpr rfl).1.1

lemma WaveEnd.even (h : WaveEnd c T W) (hq : c.PulseStatement) : EvenZ W := by
  rcases h with hw|rfl
  · exact hw.2.2.2.1
  exact hq.2.2.1

lemma Wave.tail_cap (hw : Wave c.upper W T) (hc : c.Lines)
    (hR : 0 ≤ R) (h : W (0,R) ≤ c.upper 0)
    (s z : ℝ) (hz : R ≤ z) (hz' : z ≤ T-R) : W (s,z) ≤ c.upper 0 := by
  have ha (t : ℝ) (ht : R ≤ t) (ht' : t ≤ T/2) : W (0,t) ≤ c.upper 0 :=
    ((hw.strict 0).antitoneOn ⟨hR,ht.trans ht'⟩ ⟨hR.trans ht,ht'⟩ ht).trans h
  apply (hw.1.max_normal hc.isUpper s z).trans
  rcases le_total z (T/2) with he|he
  · exact ha z hz he
  have he' : W (0,z) = W (0,T-z) := by
    simpa only [shift,show -(T-z)+T = z by ring,hw.2.2.2.1 _ _]
      using congrFun hw.2.2.1 (0,-(T-z))
  rw [he']
  exact ha _ (by linarith) (by linarith)

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

lemma long_values (p : Pt) {ε : ℝ} (he : c.Q p < ε) :
    ∀ᶠ T in atTop, ∀ W, Wave c.upper W T → W p < ε := by
  by_contra hn
  obtain ⟨a,ha,hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  push Not at hb
  choose F hf hbad using hb
  have ht := tendsto_pi_nhds.mp (hc.long_wave hq hf ha) p
  exact he.not_ge (ge_of_tendsto' ht hbad)

lemma long_tail_cap :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ T in atTop, ∀ W, WaveEnd c T W →
      ∀ s z, R ≤ z → z ≤ T-R → W (s,z) ≤ c.upper 0 := by
  have hu := hc.isUpper
  have hp := ((hq.2.1 _).mpr rfl).1
  obtain ⟨D,hD⟩ := hp.decays hu _ (hu.pos 0)
  let R := max 0 D
  have hm (s z : ℝ) (hz : R ≤ z) : c.Q (s,z) < c.upper 0 :=
    (le_abs_self _).trans_lt (hD _ ((le_max_right _ _).trans
      (hz.trans ((le_abs_self z).trans (snd_le_mag (s,z))))))
  refine ⟨R,le_max_left ..,?_⟩
  filter_upwards [hc.long_values hq (0,R) (hm _ _ le_rfl)] with T ht W hw
  rcases hw with hw|rfl
  · exact hw.tail_cap hc (le_max_left ..) (ht _ hw).le
  exact fun s z hz _ => (hm s z hz).le

theorem end_estimate :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ T in atTop, ∀ W, WaveEnd c T W →
      ∀ p : Pt, |p.2| ≤ T/2 → |W p| ≤ C * Real.exp (-b*|p.2|) := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨R,_,hr⟩ := hc.long_tail_cap hq
  let b := Real.sqrt (c.upper 0)
  have hpos : 0 < b := Real.sqrt_pos.mpr (hc.isUpper.pos _)
  refine ⟨2*B*Real.exp (b*R),b,by positivity,hpos,?_⟩
  filter_upwards [hr] with T ht W hw p hp
  have h := hw.cell hq
  have hm (x : Pt) : swapField W x ≤ B := (h.bound _).trans (hb _ h)
  have he (x : Pt) (hx : R ≤ x.1) (hx' : x.1 ≤ T-R) :
      b^2 * swapField W x ≤ lap (swapField W) x := by
    have hs : c.upper 0 ≤ 2*c.upper x.2 - W (x.2,x.1) := by
      linarith only [hc.isUpper.minimum x.2,ht W hw x.2 x.1 hx hx']
    rw [show b^2 = c.upper 0 from Real.sq_sqrt (hc.isUpper.pos _).le,lap_swap,swapField]
    linarith only [h.1.2 (x.2,x.1),mul_le_mul_of_nonneg_right hs (h.2.2 (x.2,x.1)).le]
  have he' := strip_exponential (smooth_swap h.1.1) hB hpos hm he (|p.2|,p.1) hp
  rw [abs_of_pos (h.2.2 _)]
  change W (p.1,|p.2|) ≤ _ at he'
  rcases le_total 0 p.2 with hz|hz
  · rw [abs_of_nonneg hz] at he' ⊢
    exact he'
  rw [abs_of_nonpos hz] at he' ⊢
  rw [(hw.even hq) _ _] at he'
  exact he'

end Cells.Lines
end Tangential
