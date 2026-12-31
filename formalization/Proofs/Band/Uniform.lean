module
public import Proofs.Band.Pair

/-! A sequence of counterexamples with freely varying multiplier
would contradict the normalized current limit. -/
public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Tail Real
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line}

lemma leading (c : Cells) (T β : ℝ) :
    c.leadingBand T β = -(2*c.μ^3*c.CQ^2/c.Mz)*width c T β^2 := by
  rw [Cells.leadingBand,width,div_pow,amp_sq,neg_mul c.μ,exp_neg,gap]
  ring

lemma negative (hc : c.Lines) (hq : c.PulseStatement) :
    -(2*c.μ^3*c.CQ^2/c.Mz) < 0 := by
  have hp := CQ_pos hc hq
  have hm := hc.Mz_pos hq
  have hu := hc.mu_pos
  exact neg_neg_of_pos (by positivity)

lemma Family.ratio (r : Family c) :
    Tendsto (fun n => r.a n / c.leadingBand (r.T n) (r.β n)) atTop (𝓝 1) := by
  have he := r.scaled_limit.div_const (-(2*c.μ^3*c.CQ^2/c.Mz))
  rw [div_self (negative r.lines r.pulse).ne] at he
  exact he.congr fun n => by rw [leading,Family.d,div_div, mul_comm (width _ _ _ ^ 2)]

theorem uniform (h : PeriodData c F P) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ β : ℝ, ¬IntegerTwist β →
      let a := twistLevel L β (c.U (c.W L)) 2
      c.leadingBand L β < 0 ∧ |a / c.leadingBand L β - 1| ≤ ε := by
  have hq := h.planar.pulse
  have hh := negative h.lines hq
  have hn (L β : ℝ) (hb : ¬IntegerTwist β) : c.leadingBand L β < 0 := by
    rw [leading]; exact mul_neg_of_neg_of_pos hh (pow_pos (width_pos c L hb) _)
  suffices hs : ∀ᶠ L in atTop, ∀ β : ℝ, ¬IntegerTwist β →
      |twistLevel L β (c.U (c.W L)) 2 / c.leadingBand L β - 1| ≤ ε from
    hs.mono fun L hl β hb => ⟨hn L β hb,hl β hb⟩
  by_contra hb
  obtain ⟨T,ht,hbad⟩ := frequently_iff_seq_forall.mp ((not_eventually.mp hb).and_eventually
    ((eventually_gt_atTop c.LStar).and (normalized h.toValleyPath hq)))
  have hw (n) := h.planar.wave (hbad n).2.1
  have hβ (n) : ∃ β : ℝ, ¬IntegerTwist β ∧
      ε < |twistLevel (T n) β (c.U (c.W (T n))) 2 / c.leadingBand (T n) β - 1| := by
    have hf := (hbad n).1
    push Not at hf
    exact hf
  choose β ht' hd using hβ
  let a (n : ℕ) := twistLevel (T n) (β n) (c.U (c.W (T n))) 2
  have ha : Tendsto a atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [ht.eventually (second_small h.toValleyPath (half_pos hδ))] with n h'
    rw [Real.dist_eq,sub_zero]
    exact (h' _ (hw n) (β n)).trans_lt (half_lt_self hδ)
  choose v hv using fun n => (hbad n).2.2 _ (hw n) (β n)
  let r : Family c := ⟨h.lines,hq,T,β,a,fun n => c.W (T n),v,ht,ha,ht',hv⟩
  obtain ⟨n,h₁⟩ := (Metric.tendsto_nhds.mp r.ratio ε he).exists
  rw [Real.dist_eq] at h₁
  exact (hd n).not_ge h₁.le

end Tangential.Band
