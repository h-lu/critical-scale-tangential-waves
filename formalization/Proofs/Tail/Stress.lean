module
public import Proofs.Tail.Section

/-! The leading stress is the product of the two rescaled traces.
The cubic term is of lower order. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Real
open scoped Topology
variable {c : Cells} {C D B : ℝ} {F : ℝ → Field} {P : Line}
variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {G : α → Field} {T : α → ℝ}

namespace Tail

lemma pair_limit {X Y : α → Line} {f g : Line}
    (hb : ∀ᶠ i in l, Regular C D (X i))
    (hh : ∀ᶠ i in l, Continuous (Y i) ∧ ∀ s, |Y i s| ≤ B)
    (hf : ∀ s, Tendsto (fun i => X i s) l (𝓝 (f s)))
    (hg : ∀ s, Tendsto (fun i => Y i s) l (𝓝 (g s))) :
    Tendsto (fun i => ∫ s, X i s*Y i s) l (𝓝 (∫ s, f s*g s)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (((exp_abs_int one_pos).const_mul C).mul_const B)
    (Eventually.of_forall fun s => (hf s).mul (hg s))
  · filter_upwards [hb,hh] with i h k
    exact (h.1.mul k.1).aestronglyMeasurable
  filter_upwards [hb,hh] with i h k
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h.2.1 s) (k.2 s) (abs_nonneg _) ((abs_nonneg _).trans (h.2.1 s))

lemma stress_limit (hc : c.Lines) (hq : c.PulseStatement)
    (hG : ∀ᶠ i in l, Wave c.upper (G i) (T i)) (ht : Tendsto T l atTop) :
    Tendsto (fun i => amp c (T i)^2 * c.stress (G i) 0) l (𝓝 (2*c.μ^2*c.CQ^2)) := by
  obtain ⟨A,hA,ha⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,D,B,E,hC,_,hB,_,hh⟩ := trace_bounds hc hq hG ht
  let X (i : α) := trace c (T i) (G i)
  let Y (i : α) := trace c (T i) (dy (dy (G i)))
  let Z (i : α) := fun s => G i (s,T i/2)
  have hx := trace_limit hc hq hG ht
  have hz (s : ℝ) : Tendsto (fun i => Z i s) l (𝓝 0) := by
    refine ((hx s).div_atTop (amp_top hc ht)).congr' ?_
    filter_upwards with i
    exact mul_div_cancel_left₀ _ (amp_pos ..).ne'
  have hp : Tendsto (fun i => ∫ s, X i s*Y i s) l (𝓝 (4*c.μ^2*c.CQ^2)) := by
    have he := pair_limit (X:=X) (Y:=Y) (B:=B) (hh.mono fun _ h => h.1)
      (hh.mono fun _ h => ⟨h.2.1,fun s => (h.2.2.1 s).trans (unweight hB _)⟩)
      hx (accel_limit hc hq hG ht)
    simp_rw [show ∀ s, 2*c.CQ*c.φplus s*(c.μ^2*(2*c.CQ)*c.φplus s) =
      4*c.μ^2*c.CQ^2*c.φplus s^2 from fun s => by ring] at he
    rwa [integral_const_mul,hc.upper_mode.2.1,mul_one] at he
  have hq' : Tendsto (fun i => ∫ s, X i s*(X i s*Z i s)) l (𝓝 0) := by
    have hb : ∀ᶠ i in l, Continuous (fun s => X i s*Z i s) ∧
        ∀ s, |X i s*Z i s| ≤ C*A := by
      filter_upwards [hG,hh] with i hw hi
      refine ⟨hi.1.1.mul (hw.1.1.1.continuous.comp (continuous_id.prodMk continuous_const)),
        fun s => ?_⟩
      rw [abs_mul]
      exact mul_le_mul ((hi.1.2.1 s).trans (unweight hC _))
        ((hw.1.2.1.le_sup _).trans (ha _ hw.1)) (abs_nonneg _) hC.le
    simpa only [mul_zero,integral_zero] using pair_limit (X:=X)
      (Y:=fun i s => X i s*Z i s) (hh.mono fun _ h => h.1) hb hx (fun s => (hx s).mul (hz s))
  have hk := (hq'.div_const 6).add (hp.div_const 2)
  rw [show (0:ℝ)/6+4*c.μ^2*c.CQ^2/2 = 2*c.μ^2*c.CQ^2 by ring] at hk
  apply hk.congr'
  filter_upwards [hG] with i hw
  have hm := hw.1.turning hc.isUpper hw.dy_half
  change c.stress (G i) (T i/2) = _ at hm
  rw [← hc.stress_constant _ hw.1 (T i/2),hm]
  simp only [X,Y,Z,trace]
  simp_rw [show ∀ s, amp c (T i)*G i (s,T i/2)*(amp c (T i)*G i (s,T i/2)*G i (s,T i/2)) =
    amp c (T i)^2 * G i (s,T i/2)^3 from fun s => by ring,
    show ∀ s, amp c (T i)*G i (s,T i/2)*(amp c (T i)*dy (dy (G i)) (s,T i/2)) =
    amp c (T i)^2 * (G i (s,T i/2)*dy (dy (G i)) (s,T i/2)) from fun s => by ring,
    integral_const_mul]
  ring

lemma amp_sq (c : Cells) (t : ℝ) : amp c t^2 = exp (c.μ*t) := by
  rw [amp,← Real.exp_nat_mul]
  push_cast
  ring_nf

end Tail

open Tail in
theorem PeriodData.stress_asymptotic (h : PeriodData c F P) :
    EquivalentAt id (fun H => 2*c.μ^2*c.CQ^2*exp (-c.μ*c.L H)) (𝓝[>] 0) := by
  have hc := h.lines
  have hq := h.planar.pulse
  have hk : 0 < 2*c.μ^2*c.CQ^2 := by have := hc.mu_pos; have := CQ_pos hc hq; positivity
  have hi : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 c.HStar := Ioo_mem_nhdsGT hc.hStar_pos
  have ht : Tendsto c.L (𝓝[>] 0) atTop := h.length_eq.symm ▸ h.toValleyPath.length_zero
  have hh := stress_limit (G:=c.WH) hc hq (hi.mono fun _ hx =>
    h.planar.wave (h.bij.mapsTo hx)) ht
  refine ⟨Eventually.of_forall fun x => (mul_pos hk (exp_pos _)).ne',?_⟩
  have he := hh.div_const (2*c.μ^2*c.CQ^2)
  rw [div_self hk.ne'] at he
  apply he.congr'
  filter_upwards [hi] with x hx
  have hs : c.stress (c.WH x) 0 = x := h.left hx
  rw [hs,amp_sq,neg_mul,exp_neg,id]
  field_simp

end Tangential
