module
public import Proofs.Iteration.Preserve

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h : ℝ}

/-- A pair of strict wall barriers with the reaction increasing between them. -/
structure Pair (g : Geometry) (h : ℝ) where
  geo : g.Admissible
  pos : 0 < h
  l : Field
  v : Field
  lo : Classical g.Ω l
  hi : Classical g.Ω v
  left : Lower g.Ω l
  right : Upper g.Ω v
  ordered : ∀ p ∈ g.closed, l p ≤ v p
  δ : ℝ
  small : 0 < δ
  gap : ∀ p ∈ g.closed, δ ≤ l p - g.p p
  lower : ∀ p ∈ g.Ω, -(h^3)*lap l p + (l p-g.p p)^2 - g.q p ^ 2 ≤ 0
  upper : ∀ p ∈ g.Ω, 0 ≤ -(h^3)*lap v p + (v p-g.p p)^2 - g.q p ^ 2

namespace Pair
variable (b : Pair g h)

include b in
lemma d : Domain g.Ω := domain b.geo
def L : Space g.Ω := restrict b.lo.1.continuousOn
def U : Space g.Ω := restrict b.hi.1.continuousOn
abbrev Box := ↥(Icc b.L b.U)

lemma bounds (w : b.Box) (p : closure g.Ω) : w.val p ∈ Icc (b.l p) (b.v p) :=
  ⟨w.property.1 p,w.property.2 p⟩

lemma large : ∃ M : ℝ, b.δ ≤ M ∧ ∀ p ∈ g.closed, b.v p - g.p p ≤ M := by
  obtain ⟨M,hM⟩ := b.geo.compact.exists_bound_of_continuousOn
    (b.hi.1.continuousOn.sub b.geo.smooth_p.continuousOn)
  exact ⟨max b.δ M,le_max_left ..,fun p hp =>
    (le_abs_self _).trans ((hM p hp).trans (le_max_right ..))⟩

def A := 1 + 2*b.large.choose / h^3
def speed := b.A - 2*b.δ/h^3

lemma one : 1 ≤ b.A := by
  have := b.small.trans_le b.large.choose_spec.1
  have := b.pos
  exact le_add_of_nonneg_right (by positivity)

lemma Apos : 0 < b.A := zero_lt_one.trans_le b.one

lemma cost : 0 ≤ b.speed ∧ b.speed < b.A := by
  have hp := b.pos
  have hd := b.small
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    b.large.choose_spec.1 (show (0:ℝ) ≤ 2 by norm_num)) (by positivity : 0 ≤ h^3)
  unfold speed A
  constructor
  · linarith only [hh]
  exact sub_lt_self _ (by positivity)

def response (p : Pt) (t : ℝ) := b.A*t + (g.q p^2 - (t-g.p p)^2)/h^3

lemma slope (p : closure g.Ω) {s t : ℝ} (hs : s ∈ Icc (b.l p) (b.v p))
    (ht : t ∈ Icc (b.l p) (b.v p)) :
    ∃ m : ℝ, m ∈ Icc 0 b.speed ∧ b.response p s - b.response p t = m*(s-t) := by
  let m := (s+t-2*g.p p)/h^3
  have hp := b.pos
  have h₁ : 2*b.δ/h^3 ≤ m := div_le_div_of_nonneg_right
    (by linarith only [b.gap p p.2,hs.1,ht.1]) (by positivity)
  have h₂ : m ≤ 2*b.large.choose/h^3 := div_le_div_of_nonneg_right
    (by linarith only [b.large.choose_spec.2 p p.2,hs.2,ht.2]) (by positivity)
  refine ⟨b.A-m,⟨sub_nonneg.mpr (h₂.trans (le_add_of_nonneg_left zero_le_one)),
    sub_le_sub_left h₁ _⟩,?_⟩
  unfold response m
  ring

end Pair

end Tangential.Wall.Iteration
