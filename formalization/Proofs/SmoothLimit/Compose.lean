module
public import Proofs.SmoothLimit.Moving

/-! Compact sets stay bounded under changes of variables with bounded coordinate families. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

variable {A : Maps} {F : ℕ → Field} {f : Field} {a b : Steps} {l r : ℝ}

structure ConfinedMap (A : Maps) : Prop where
  fst : Bounded (first A)
  snd : Bounded (second A)

namespace ConfinedMap

lemma moving (h : ConfinedMap A) : Moving A :=
  ⟨fun n => (h.fst.smooth n).prodMk (h.snd.smooth n),
    h.fst.x,h.fst.y,h.snd.x,h.snd.y⟩

lemma range (h : ConfinedMap A) {K : Set Pt} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ p ∈ K, ‖A n p‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := h.fst.val K hk
  obtain ⟨D,hD,hd⟩ := h.snd.val K hk
  refine ⟨max B D,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hb,hd] with n hn hm x hx
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max (hn x hx) (hm x hx)

lemma bound_over (h : ConfinedMap A) (hf : Limited F) : Over A F := by
  intro K hk
  obtain ⟨B,_,hb⟩ := h.range hk
  obtain ⟨C,hC,hc⟩ := hf _ (isCompact_closedBall (0:Pt) B)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hc] with n hn hm x hx
  exact hm _ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hn x hx))

lemma compose (h : ConfinedMap A) (hf : Bounded F) : Bounded (pull A F) :=
  fun k => h.moving.compose (Higher.map (fun _ => h.bound_over) (hf k))

lemma fixed_comp (h : ConfinedMap A) (hf : ContDiff ℝ ∞ f) :
    Bounded (fun n => f ∘ A n) := h.compose (fixed hf)

end ConfinedMap

def chart (a b : Steps) : Maps := fun n p => (a n + b n*p.2,b n*p.1)

lemma chart_control (ha : Tendsto a atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 r)) :
    ConfinedMap (chart a b) :=
  ⟨(constant ha).add ((constant hb).mul (fixed contDiff_snd)),
    (constant hb).mul (fixed contDiff_fst)⟩

lemma chart_x (hf : Differentiable ℝ f) (n : ℕ) :
    dx (f ∘ chart a b n) = b n • (dy f ∘ chart a b n) := by
  ext p
  have hh := (slice_y hf (chart a b n p)).comp p.1 ((hasDerivAt_id' p.1).const_mul (b n))
  exact hh.deriv.trans (by simp [chart,mul_comm])

lemma chart_y (hf : Differentiable ℝ f) (n : ℕ) :
    dy (f ∘ chart a b n) = b n • (dx f ∘ chart a b n) := by
  ext p
  have hh := (slice_x hf (chart a b n p)).comp p.2
    (((hasDerivAt_id' p.2).const_mul (b n)).const_add (a n))
  exact hh.deriv.trans (by simp [chart,mul_comm])

end Tangential.SmoothLimit

