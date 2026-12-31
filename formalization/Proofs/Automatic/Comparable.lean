module
public import Proofs.Automatic.Outermost

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {X Y : ℕ → Pt}
namespace Drift
variable (s : Drift g A a C)

lemma flat (hx : ∀ n, X n ∈ g.closed) (hw : ∀ n, (s.b n).w (X n) = 1)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y, dist y (X n) ≤ R*(s.b n).r →
      y ∈ g.Ω ∧ (s.b n).p y ≤ |g.q (X n)|+ε*(s.b n).M := by
  obtain ⟨d⟩ := Jet.chart_exists s.geo
  have hq := d.mul_smooth s.geo.smooth_q
  obtain ⟨K,hK⟩ := hq.smooth.lipschitzWith_of_hasCompactSupport hq.compact (by simp)
  let L := max 1 R
  have hl : 0 < L := one_pos.trans_le (le_max_left ..)
  have hi := (s.radius.const_mul L).add (s.near hx (s.peak_q hx hw))
  have hu := ((s.relative.const_mul L).const_mul (K:ℝ)).add (s.ratio.const_mul C)
  simp only [mul_zero,add_zero] at hi hu
  filter_upwards [hi.eventually (ge_mem_nhds d.positive),hu.eventually (ge_mem_nhds hε)]
    with n hn ht y hy
  have h₁ := chart_ball d (X n) (L*(s.b n).r) hn
  have h₂ := h₁ (Metric.mem_closedBall_self (mul_pos hl (s.b n).rp).le)
  have h₃ := hy.trans (mul_le_mul_of_nonneg_right (le_max_right 1 R) (s.b n).rp.le)
  have h₄ := h₁ (Metric.mem_closedBall.mpr h₃)
  have hd := (hK.dist_le_mul y (X n)).trans (mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)
  change dist (d.q _) (d.q _) ≤ _ at hd
  rw [d.q_eq h₄,d.q_eq h₂,Real.dist_eq] at hd
  have he : (K:ℝ)*(L*(s.b n).r)+C*(s.b n).h ≤ ε*(s.b n).M := by
    rw [← div_le_iff₀ (s.b n).mp,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc]
    exact ht
  refine ⟨d.inside h₄,((s.b n).bound (subset_closure (d.inside h₄))).trans ?_⟩
  linarith only [he,(abs_sub_abs_le_abs_sub _ _).trans hd]

lemma core (hx : ∀ n, X n ∈ g.closed) (hw : ∀ n, (s.b n).w (X n) = 1) :
    ∀ᶠ n in atTop, Core g.Ω (s.b n).r (s.b n).w (X n) (amount 5 1) := by
  have hC := s.ratio.const_mul C
  rw [mul_zero] at hC
  filter_upwards [s.flat hx hw 1 1 one_pos,hC.eventually (ge_mem_nhds one_pos)]
    with n hn ht
  refine (s.b n).state.core one_pos le_rfl (fun _ hy => (hn _ (Metric.mem_closedBall.mp hy)).1)
    (by norm_num) (fun y hy => ?_) (by rw [hw n];norm_num)
  have hl := (hn _ (Metric.mem_closedBall.mp hy)).2
  rw [← mul_div_assoc,div_le_iff₀ (s.b n).mp] at ht
  rw [(s.b n).p_val,div_le_iff₀ (s.b n).mp]
  linarith only [ht,hl,((s.b n).peak_values (hx n) (hw n)).2.2]

lemma comparable (hY : ∀ n, Outermost (s.b n) (Y n)) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ n in atTop, l*(s.b n).M ≤ |g.q (Y n)| := by
  choose X hx hw using fun n => (s.b n).top
  obtain ⟨R,q,_,hq,he⟩ := Peak.core_pair (g:=g) (A:=A) (a:=a) (C:=C)
    (amount_pos (show (0:ℝ) < 5 by norm_num) one_pos)
  have hp : 0 < q/4 := by positivity
  refine ⟨q/4,hp,?_⟩
  filter_upwards [s.core hx hw,s.flat hx hw R (q/4) hp] with n hn ht
  obtain ⟨y,_,hy,hp'⟩ := (he (s.b n) (X n) hn).1
  have hi := (hY n).last (X n) (hx n) ((((s.b n).peak_values (hx n) (hw n)).2.1).trans
    (sub_le_self _ (half_pos (s.b n).mp).le))
  linarith only [hp',hi,(ht y hy).2]

end Drift

end Tangential.Wall.Automatic
