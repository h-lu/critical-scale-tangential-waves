module
public import Proofs.Continuation.Range

/-! A finite difference estimate uniform over positive cells gives
convergence of the tangential jets at moving points. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology
variable {α : Type*} {l : Filter α} {V : Line} {W : Field}
  {F : α → Field} {p : Pt} {x : α → Pt} {B : ℝ}

lemma IsUpper.tangent_bounds (hV : IsUpper V) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell V W → ∀ x, |(dy^[j] W) x| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hV.amplitude_cap
  obtain ⟨C,hC,h⟩ := hV.uniform_mixed A 1 hA one_pos 0 j
  refine ⟨C,hC,fun W hw x => ?_⟩
  have he := h W hw (fun p _ => (hw.2.1.le_sup _).trans (ha _ hw)) x
  rw [mixed_eq,Function.iterate_zero_apply] at he
  exact he.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by simp)))

lemma slope_estimate (hd : ContDiff ℝ 2 W) (hb : ∀ x, |dy (dy W) x| ≤ B)
    (p : Pt) {t : ℝ} (ht : 0 < t) :
    |(W (p.1,p.2+t)-W p)/t - dy W p| ≤ B*t := by
  obtain ⟨a,ha,he⟩ := mv_step (u:=fun z => W (p.1,z)) (v:=fun z => dy W (p.1,z))
    (fun z _ => slice_y (hd.differentiable (by decide)) (p.1,z)) (lt_add_of_pos_right p.2 ht)
  rw [add_sub_cancel_left,Prod.mk.eta] at he
  rw [he,mul_div_cancel_left₀ _ ht.ne']
  have hh := line_dist_le (g:=fun z => dy W (p.1,z)) (h:=fun z => dy (dy W) (p.1,z))
    (fun z => slice_y (diff_dy hd) (p.1,z)) (fun z => hb _) a p.2
  rw [abs_of_pos (sub_pos.mpr ha.1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [ha.2]) ((abs_nonneg _).trans (hb 0)))

lemma tangent_limit (hd : ContDiff ℝ 2 W) (hb : ∀ q, |dy (dy W) q| ≤ B) (hB : 0 < B)
    (hF : ∀ᶠ i in l, ContDiff ℝ 2 (F i) ∧ ∀ q, |dy (dy (F i)) q| ≤ B)
    (hf : ∀ t, Tendsto (fun i => F i ((x i).1,(x i).2+t)) l (𝓝 (W (p.1,p.2+t)))) :
    Tendsto (fun i => dy (F i) (x i)) l (𝓝 (dy W p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε/4/B
  have ht : 0 < t := by unfold t; positivity
  have he : B*t = ε/4 := mul_div_cancel₀ _ hB.ne'
  have h0 : Tendsto (fun i => F i (x i)) l (𝓝 (W p)) := by simpa only [add_zero] using hf 0
  have h := ((hf t).sub h0).div_const t
  filter_upwards [hF,(Metric.tendsto_nhds.mp h) (ε/4) (by positivity)] with i hi hh
  have ha := slope_estimate hd hb p ht
  have hc := slope_estimate hi.1 hi.2 (x i) ht
  rw [Real.dist_eq] at hh ⊢
  rw [he] at ha hc
  rw [abs_lt] at hh ⊢
  rw [abs_le] at ha hc
  constructor <;> linarith

end Tangential
