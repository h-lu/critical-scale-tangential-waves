module
public import Proofs.IndexLimit.Near

/-! Stable upper and lower counts on any fixed block, including the entire unbounded normal tail. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

lemma room (hu : Matched U) (hd : 0 < δ) :
    (∃ α > 0, α < 1 ∧ ∀ x, α*(2*U x-δ/2) < 2*U x) ∧
      (∃ α > 1, ∀ x, 2*U x < α*(2*U x+δ)) := by
  obtain ⟨M,hM⟩ := hu.2.2
  have hh (x) : -M ≤ U x := by linarith [(abs_le.mp (hM x trivial)).1,abs_nonneg x.1]
  constructor
  · have ht : Tendsto (fun α : ℝ => α*(-2*M-δ/2)) (𝓝[<] 1) (𝓝 (1*(-2*M-δ/2))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    have hx : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α ∧ α < 1 ∧ α*(-2*M-δ/2) < -2*M := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin,
        ht.eventually (gt_mem_nhds (show 1*(-2*M-δ/2) < -2*M by linarith))] with α ha ha' he
      exact ⟨ha,ha',he⟩
    obtain ⟨α,ha,ha',he⟩ := hx.exists
    refine ⟨α,ha,ha',fun x => ?_⟩
    linarith only [he,mul_le_mul_of_nonneg_left (hh x) (sub_nonneg.mpr ha'.le)]
  have ht : Tendsto (fun α : ℝ => α*(-2*M+δ)) (𝓝[>] 1) (𝓝 (1*(-2*M+δ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  have hx : ∀ᶠ α : ℝ in 𝓝[>] 1, 1 < α ∧ -2*M < α*(-2*M+δ) := by
    filter_upwards [self_mem_nhdsWithin,
      ht.eventually (lt_mem_nhds (show -2*M < 1*(-2*M+δ) by linarith))] with α ha he
    exact ⟨ha,he⟩
  obtain ⟨α,ha,he⟩ := hx.exists
  refine ⟨α,ha,fun x => ?_⟩
  linarith only [he,mul_le_mul_of_nonneg_left (hh x) (sub_nonneg.mpr ha.le)]

namespace Near

variable (w : Near F U)
include w

lemma upper (hd : 0 < δ) (h : IndexStrip.Rank T U δ n) :
    ∀ᶠ k in atTop, (F k).Upper 0 T n := by
  obtain ⟨e,D,he,_,hb⟩ := w.bounded
  obtain ⟨α,ha,ha',hg⟩ := (room w.matched hd).1
  obtain ⟨L,_,hl⟩ := zone he D (α*(δ/2))
  obtain ⟨R,hR,hr,χ,hw⟩ := normal (half_pos hd) L
  filter_upwards [hb,w.outer.eventually (eventually_gt_atTop (2*R)),
    w.below ha' hg (2*R) T] with k hk ho hi
  refine Comparison.upper ⟨ha,hd,ho,?_,hi⟩ hr hw w.matched h
  intro x hx hh
  obtain ⟨h₁,h₂,h₃⟩ := hk.confine x hx.1
  exact ⟨he.le.trans h₁,he.le.trans h₂,(hl x (hR.le.trans hh)).trans h₃⟩

lemma lower (h : Buffered T U n) : ∀ᶠ k in atTop, (F k).Lower 0 T n := by
  obtain ⟨R,_,δ,hd,G,hG,hq⟩ := h
  obtain ⟨α,ha,hg⟩ := (room w.matched hd).2
  obtain ⟨_,_,_,_,hb⟩ := w.bounded
  filter_upwards [hb,w.expand.eventually (eventually_ge_atTop R),w.above ha hg R T] with k hk hr hi
  exact IndexBlock.lower hk.continuous w.matched (zero_lt_one.trans ha) hr hG hq hi

lemma remainders (hc : c.Lines) (hM : 0 < M) :
    ∃ n, ∀ᶠ k in atTop, ∀ a b, a ≤ b → b-a ≤ M → (F k).Upper a b n := by
  obtain ⟨e,D,he,hD,hb⟩ := w.bounded
  obtain ⟨R,_,n,hn⟩ := crude hc he hD hM
  refine ⟨n,?_⟩
  filter_upwards [hb,w.outer.eventually (eventually_gt_atTop R)] with k hk ho
  exact hn (F k) hk ho

end Near

end Tangential.IndexLimit
