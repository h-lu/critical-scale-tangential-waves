module
public import Proofs.Band.Difference

/-! A sequence of normalized modes with arbitrary nontrivial
multipliers. The small parameter is the distance of the multiplier
from one divided by the exponential half-period scale. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist Tail
open scoped Topology ContDiff
variable {c : Cells} {W : Field} {T β a ε D Y M : ℝ} {v : CField}

def width (c : Cells) (T β : ℝ) := ‖gap β‖ / amp c T

lemma width_pos (c : Cells) (T : ℝ) (hb : ¬IntegerTwist β) :
    0 < width c T β := div_pos (norm_pos_iff.mpr (gap_nonzero hb)) (amp_pos ..)

lemma width_le (c : Cells) (T β : ℝ) : width c T β ≤ 2 / amp c T :=
  div_le_div_of_nonneg_right (gap_le _) (amp_pos ..).le

lemma slope_bound (hc : c.Lines) : ∃ Y : ℝ, 0 < Y ∧
    ∀ {T W}, Wave c.upper W T → ∀ p, |dy W p| ≤ Y := by
  obtain ⟨A,hA,ha⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,hC,h⟩ := hc.isUpper.uniform_mixed A 1 hA one_pos 0 1
  refine ⟨C,hC,fun {_ _} hw p => ?_⟩
  have hh := h _ hw.1 (fun x _ => (hw.1.2.1.le_sup x).trans (ha _ hw.1)) p
  rw [mixed_eq] at hh
  exact hh.trans (unweight hC _)

lemma Mode.estimate (h : Mode c T β a W v) (hc : c.Lines)
    (ht : Control c T ε) (hv : size T v M)
    (hd : ∀ s, |trace c T (dy (dy W)) s| ≤ D) (p : Pt) (hp : p ∈ window T) :
    ε * ‖defect W v p‖ ≤ |a| * M + width c T β * D := by
  have ha := amp_pos c T
  have hh (s : ℝ) : |dy (dy W) (s,T/2)| ≤ D / amp c T := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm,← abs_of_pos ha,← abs_mul]
    exact hd s
  rw [width,div_mul_eq_mul_div,mul_div_assoc]
  exact (h.pinned hc hv hh).bound ht p hp

lemma Mode.uniform (h : Mode c T β a W v) (hc : c.Lines) (ht : Control c T ε)
    (hT : 2 < T) (ha : |a| ≤ ε/2) (hw : width c T β ≤ 1)
    (hy : ∀ p, |dy W p| ≤ Y) (hD : 0 < D)
    (hd : ∀ s, |trace c T (dy (dy W)) s| ≤ D) :
    size T v (2*(Y+D/ε)) := by
  obtain ⟨q,hq,_,hu⟩ := mode_peak hc h.wave (h.mode hT)
  have he : ‖v q‖ ≤ ‖defect W v q‖ + Y := by
    have hh := norm_le_norm_sub_add (v q) (realField (dy W) q)
    rw [realField,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add le_rfl (hy _))
  have hp := ht.pos
  intro p hpt
  refine (hu p hpt).trans ?_
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm,mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [h.estimate hc ht hu hd q hq,mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_right ha (norm_nonneg (v q)),mul_le_mul_of_nonneg_right hw hD.le]

structure Family (c : Cells) where
  lines : c.Lines
  pulse : c.PulseStatement
  T : ℕ → ℝ
  β : ℕ → ℝ
  a : ℕ → ℝ
  W : ℕ → Field
  v : ℕ → CField
  top : Tendsto T atTop atTop
  small : Tendsto a atTop (𝓝 0)
  twist : ∀ n, ¬IntegerTwist (β n)
  mode : ∀ n, Mode c (T n) (β n) (a n) (W n) (v n)

namespace Family
variable (r : Family c)

def d (n : ℕ) := width c (r.T n) (r.β n)
def A (n : ℕ) := amp c (r.T n)
def error (n : ℕ) := defect (r.W n) (r.v n)
def g (n : ℕ) := trace c (r.T n) (dy (dy (r.W n)))

lemma wave (n) : Wave c.upper (r.W n) (r.T n) := (r.mode n).wave
lemma waves : ∀ᶠ n in atTop, Wave c.upper (r.W n) (r.T n) := Eventually.of_forall r.wave
lemma d_pos (n) : 0 < r.d n := width_pos c _ (r.twist n)
lemma A_pos (n) : 0 < r.A n := amp_pos ..
lemma growth : Tendsto r.A atTop atTop := amp_top r.lines r.top
lemma d_zero : Tendsto r.d atTop (𝓝 0) :=
  squeeze_zero (fun n => (r.d_pos n).le) (fun n => width_le c (r.T n) (r.β n))
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop r.growth)
lemma g_bound : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ s, |r.g n s| ≤ D * Real.exp (-1*|s|) := by
  obtain ⟨_,_,B,_,_,_,hB,_,hh⟩ := trace_bounds r.lines r.pulse r.waves r.top
  exact ⟨B,hB,hh.mono fun _ h => h.2.2.1⟩

lemma preliminary : ∃ M B ε : ℝ, 0 < M ∧ 0 < B ∧ 0 < ε ∧ ∀ᶠ n in atTop,
    size (r.T n) (r.v n) M ∧
      ∀ p ∈ window (r.T n), ε * ‖r.error n p‖ ≤ |r.a n| * M + r.d n * B := by
  obtain ⟨ε,he,ht⟩ := control r.lines r.pulse
  obtain ⟨Y,hY,hy⟩ := slope_bound r.lines
  obtain ⟨B,hB,hg⟩ := r.g_bound
  refine ⟨2*(Y+B/ε),B,ε,by positivity,hB,he,?_⟩
  have ha := r.small.abs
  rw [abs_zero] at ha
  filter_upwards [r.top.eventually ht,r.top.eventually (eventually_gt_atTop (2:ℝ)),
    ha.eventually (ge_mem_nhds (half_pos he)),r.d_zero.eventually (ge_mem_nhds one_pos),hg]
    with n hn ht' ha' hd hh
  have hb := fun s => (hh s).trans (unweight hB s)
  have hv := (r.mode n).uniform r.lines hn ht' ha' hd (hy (r.wave n)) hB hb
  exact ⟨hv,(r.mode n).estimate r.lines hn hv hb⟩

lemma bounded : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, size (r.T n) (r.v n) M := by
  obtain ⟨M,_,_,hM,_,_,hh⟩ := r.preliminary
  exact ⟨M,hM,hh.mono fun _ h => h.1⟩

lemma close (p : Pt) : Tendsto (fun n => r.error n p) atTop (𝓝 0) := by
  obtain ⟨M,B,ε,_,_,he,hh⟩ := r.preliminary
  have ha := ((r.small.abs.mul_const M).add (r.d_zero.mul_const B)).div_const ε
  simp only [abs_zero,zero_mul,add_zero,zero_div] at ha
  apply squeeze_zero_norm' _ ha
  filter_upwards [hh,r.top.eventually (eventually_ge_atTop (2*|p.2|))] with n hn hp
  rw [le_div_iff₀ he,mul_comm]
  exact hn.2 p (show |p.2| ≤ r.T n/2 by linarith)

end Family
end Tangential.Band
