module
public import Proofs.PlanarFull
public import Waves.Twists

/-! A sectionwise derivative estimate from positivity and the
second derivative, uniform in the length of the cylinder. -/
public noncomputable section
namespace Tangential
open Filter Set MeasureTheory
open scoped Topology
variable {W : Field} {V : Line} {c : Cells} {s z B : ℝ}

lemma PositiveCell.slope_sq_aux (h : PositiveCell V W)
    (hb : ∀ t, |dy (dy W) (s,t)| ≤ B) (hB : 0 < B) (hn : dy W (s,z) < 0) :
    dy W (s,z)^2 ≤ 4*B*W (s,z) := by
  let r := -dy W (s,z)/(2*B)
  have hr : 0 < r := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨a,ha,he⟩ := mv_step (u:=fun t => W (s,t)) (v:=fun t => dy W (s,t))
    (fun t _ => slice_y (h.1.1.differentiable (by decide)) (s,t)) (lt_add_of_pos_right z hr)
  rw [add_sub_cancel_left] at he
  have hh := line_dist_le (g:=fun t => dy W (s,t)) (h:=fun t => dy (dy W) (s,t))
    (fun t => slice_y (diff_dy h.1.1) (s,t)) hb a z
  rw [abs_of_pos (sub_pos.mpr ha.1)] at hh
  have hm := (le_abs_self _).trans (hh.trans
    (mul_le_mul_of_nonneg_left (show a-z ≤ r by linarith only [ha.2]) hB.le))
  have hd : r*(2*B) = -dy W (s,z) := div_mul_cancel₀ _ (by positivity)
  have hl : dy W (s,a) ≤ dy W (s,z)/2 := by linarith only [hd,hm]
  have hu := mul_le_mul_of_nonneg_left hl hr.le
  have hp := h.2.2 (s,z+r)
  have hs : -W (s,z) ≤ r * (dy W (s,z)/2) := by nlinarith only [hu,hp,he]
  nlinarith only [mul_le_mul_of_nonneg_left hs hB.le,congrArg (· * dy W (s,z)) hd]

lemma PositiveCell.slope_sq (h : PositiveCell V W) (he : EvenZ W)
    (hb : ∀ t, |dy (dy W) (s,t)| ≤ B) (hB : 0 < B) (z : ℝ) :
    dy W (s,z)^2 ≤ 4*B*W (s,z) := by
  rcases lt_trichotomy (dy W (s,z)) 0 with hn|hn|hn
  · exact h.slope_sq_aux hb hB hn
  · rw [hn,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (h.2.2 _).le
  have hh := he.odd (h.1.1.differentiable (by decide)) s z
  simpa only [hh,neg_sq,he s z] using
    h.slope_sq_aux hb hB (hh.trans_lt (neg_neg_of_pos hn))

lemma IsUpper.uniform_slope (hV : IsUpper V) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell V W → EvenZ W → ∀ p : Pt,
      dy W p ^ 2 ≤ C * Real.exp (-1 * |p.1|) * W p := by
  obtain ⟨A,hA,ha⟩ := hV.amplitude_cap
  obtain ⟨C,hC,h⟩ := hV.uniform_mixed A 1 hA one_pos 0 2
  refine ⟨4*C,by positivity,fun W hw he p => ?_⟩
  rw [mul_assoc 4]
  apply hw.slope_sq he _ (by positivity)
  intro t
  have hh := h W hw (fun x _ => (hw.2.1.le_sup x).trans (ha W hw)) (p.1,t)
  rw [mixed_eq] at hh
  exact hh

lemma Cells.Lines.long_jet {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → Field} {T : α → ℝ} (hc : c.Lines) (hq : c.PulseStatement)
    (hF : ∀ᶠ i in l, Wave c.upper (F i) (T i)) (ht : Tendsto T l atTop) (j : ℕ) (p : Pt) :
    Tendsto (fun i => (dy^[j] (F i)) p) l (𝓝 ((dy^[j] c.Q) p)) := by
  by_contra hn
  obtain ⟨S,hS,hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨a,ha,hh⟩ := frequently_iff_seq_forall.mp (hb.and_eventually hF)
  have hw (n) := (hh n).2
  have he := hc.long_wave hq hw (ht.comp ha)
  have hk := hc.isUpper.fixed_jet_limit (fun n => (hw n).1) (tendsto_pi_nhds.mp he)
    (.inr ((hq.2.1 _).mpr rfl).1.1) j p
  obtain ⟨n,h⟩ := (hk.eventually hS).exists
  exact (hh n).1 h

end Tangential
