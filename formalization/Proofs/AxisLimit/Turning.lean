module
public import Proofs.AxisLimit.Average

/-! Location of a nearby turning section from the first two traces, without a lower bound on the first trace. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

variable {f R : Field} {r : ℝ}

lemma divided_axis (h : Frame f R) (hf : SmoothRapid f) (hr : f (0,r) = 0) :
    Axis (divided f r) R := by
  refine ⟨good_of_rapid (hf.divided r),of_atlas (h.atlas hf),h.pos,h.unit,fun t => ?_⟩
  obtain ⟨a,ha,hb⟩ := h.aligned r
  have h0 := (mul_eq_zero.mp ((ha 0).symm.trans hr)).resolve_right (h.pos _).ne'
  rcases eq_or_ne t r with rfl|hne
  · obtain ⟨b,_,he⟩ := hb h0
    exact ⟨b,fun s => (divided_center _ _).trans (he s)⟩
  obtain ⟨d,hd⟩ := h.spans t
  refine ⟨d / (t-r),fun s => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hne),mul_comm,mul_divided r hf,
    hd,ha,h0,zero_mul,sub_zero]

lemma cross (hf : SmoothRapid f) (h : f (0,r)*f (0,0) ≤ 0) :
    ∃ y ∈ uIcc 0 r, f (0,y) = 0 := by
  apply intermediate_value_uIcc (a:=(0:ℝ)) (b:=r) (hf.line 0).continuous.continuousOn
  rw [mem_uIcc]
  by_cases hz : f (0,0) = 0
  · exact (le_total 0 (f (0,r))).imp (fun hp => ⟨hz.le,hp⟩) (fun hp => ⟨hp,hz.ge⟩)
  rcases lt_or_gt_of_ne hz with ha|ha
  · exact Or.inl ⟨ha.le,le_of_not_gt fun he =>
      h.not_gt (mul_pos_of_neg_of_neg he ha)⟩
  exact Or.inr ⟨nonpos_of_mul_nonpos_left h ha,ha.le⟩

lemma turning {g : ℕ → Field} {φ : Line}
    (hg : ∀ n, SmoothRapid (g n))
    (ht : Tendsto (fun n => g n (0,0)) atTop (𝓝 0))
    (hh : Near (fun n => dy (g n)) φ) (hp : φ 0 ≠ 0) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, g n (0,r n) = 0 := by
  let t n := (-2/φ 0) * g n (0,0)
  have hl : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (-2/φ 0)
  have hb := ((hh.divided hl).val 0).const_mul (-2/φ 0)
  rw [div_mul_cancel₀ _ hp] at hb
  have he : ∀ᶠ n in atTop, g n (0,t n)*g n (0,0) ≤ 0 := by
    filter_upwards [hb.eventually (gt_mem_nhds (show (-2:ℝ) < -1 by norm_num))] with n hn
    have hi := mul_divided (t n) (hg n) 0 0
    unfold t at hi ⊢
    have hh := mul_le_mul_of_nonneg_right hn.le (sq_nonneg (g n (0,0)))
    unfold t at hh
    nlinarith only [hh,congrArg (· * g n (0,0)) hi]
  have hx (n) : ∃ y ∈ uIcc 0 (t n), g n (0,t n)*g n (0,0) ≤ 0 → g n (0,y) = 0 := by
    by_cases hn : g n (0,t n)*g n (0,0) ≤ 0
    · obtain ⟨y,hy,he⟩ := cross (hg n) hn
      exact ⟨y,hy,fun _ => he⟩
    exact ⟨0,left_mem_uIcc,fun ha => (hn ha).elim⟩
  choose r hr hk using hx
  refine ⟨r,?_,he.mono fun n hn => hk n hn⟩
  have ha := (tendsto_const_nhds (x:=(0:ℝ))).min hl
  have hb' := (tendsto_const_nhds (x:=(0:ℝ))).max hl
  rw [min_self] at ha
  rw [max_self] at hb'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb' (fun n => (hr n).1) (fun n => (hr n).2)

end Tangential.AxisLimit

