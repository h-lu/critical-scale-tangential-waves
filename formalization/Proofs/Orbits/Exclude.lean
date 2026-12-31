module
public import Proofs.Orbits.End

/-! A nonperiodic end cannot approach the lower line. A slide of a
small wave, started a positive distance away from the tail, would
produce a forbidden tangency in the two scalar data. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology
variable {c : Cells} {W : Field} {σ ε A : ℝ}

lemma Period.signal {T : ℝ} (h : Period W T) (hc : c.Lines) :
    Function.Periodic (c.signal W) T := by
  intro z
  rw [← hc.signal_shift,show Tangential.shift W T = W from h]

lemma Cells.Lines.comparison_wave (hc : c.Lines) (hσ : σ ≠ 0) (hε : 0 < ε) :
    ∃ (T : ℝ) (Z : Field), 0 < T ∧ T < 2*c.LStar ∧ PositiveCell c.upper Z ∧ Period Z T ∧
      σ*(c.signal Z 0 - c.lineValue) < 0 ∧ 0 < σ*(c.signal Z (T/2) - c.lineValue) ∧
      ∀ z, |c.signal Z z - c.lineValue| < ε := by
  obtain ⟨T,Z,ht,hb,hz,hl,hu,he⟩ := hc.small_orbit hε
  have hp := hz.2.2.1
  rcases hσ.lt_or_gt with hs|hs
  · exact ⟨T,Z,ht,hb,hz.1,hp,mul_neg_of_neg_of_pos hs (sub_pos.mpr hu),
      mul_pos_of_neg_of_neg hs (sub_neg.mpr hl),he⟩
  have h0 := hp.signal hc 0
  rw [zero_add] at h0
  refine ⟨T,shift Z (T/2),ht,hb,hz.1.shift _,hp.shift _,?_,?_,fun z => ?_⟩
  · rw [hc.signal_shift,zero_add]
    exact mul_neg_of_pos_of_neg hs (sub_neg.mpr hl)
  · rw [hc.signal_shift,add_halves,h0]
    exact mul_pos hs (sub_pos.mpr hu)
  rw [hc.signal_shift]
  exact he _

lemma Aperiodic.exclude_line (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hσ : |σ| = 1) (hs : ∀ a ≥ A, 0 < σ*(c.signal W a - c.lineValue))
    (hl : Tendsto (c.signal W) atTop (𝓝 c.lineValue)) : False := by
  have hd := hc.signal_diff hw
  have hC : Continuous (fun x => σ*(c.signal W (x+A)-c.lineValue)) :=
    continuous_const.mul ((hd.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (mul_pos zero_lt_two hc.LStar_pos).le) hC.continuousOn
  have hne : σ ≠ 0 := abs_ne_zero.mp (hσ.trans_ne one_ne_zero)
  obtain ⟨T,Z,ht,hb,hz,hp,h0,hm,he⟩ := hc.comparison_wave hne (hs (x+A) (le_add_of_nonneg_left hx.1))
  have hstart (z) (hz : z ∈ Icc 0 T) :
      σ*(c.signal Z z-c.lineValue) < σ*(c.signal W (z+A)-c.lineValue) := by
    apply lt_of_lt_of_le _ (hmin (show z ∈ Icc 0 (2*c.LStar) from ⟨hz.1,hz.2.trans hb.le⟩))
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul,hσ,one_mul]
    exact he _
  obtain ⟨a,b,ha,hb⟩ := Orbit.slide ht hne hd (hc.signal_diff hz) hl (hp.signal hc)
    hs hstart h0 hm
  apply h T ht
  apply Period.unshift (a:=a)
  rw [hc.signal_contact hw hz ha hb]
  exact hp.shift _

theorem Aperiodic.signal_limit (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    ∃ m, Tendsto (c.signal W) atTop (𝓝 m) ∧ m ≠ c.lineValue := by
  obtain ⟨A,hA⟩ := h.eventually_regular hc hw
  obtain ⟨m,σ,hm,hσ,hs⟩ := Orbit.tail_limit (hc.signal_bounded hw.2.1)
    (Orbit.tail_mono (hc.signal_diff hw).continuous hA)
  exact ⟨m,hm,fun he => by rw [he] at hm hs; exact h.exclude_line hc hw hσ hs hm⟩

end Tangential
