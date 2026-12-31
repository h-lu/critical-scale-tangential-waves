module
public import Proofs.Barrier.Separate

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

structure Setup (g : Geometry) where
  geo : g.Admissible
  f : Field
  sign : Sign g.Ω f
  defines : ∀ x ∈ frontier g.Ω, Defines g.Ω x f
  d : ℝ
  pos : 0 < d
  one : d ≤ 1
  near : ∀ p ∈ g.Ω, |g.q p| ≤ d → 128*d^3 ≤ gradSq g.q p ∧ f p ≤ -d
  K : ℝ
  large : 1 ≤ K
  wall : ∀ x ∈ frontier g.Ω,
    |Iteration.Out g.Ω g.p x f| + |Iteration.Out g.Ω g.q x f| <
      K * (d/4) * Iteration.Out g.Ω f x f
  M : ℝ
  mone : 1 ≤ M
  bound : ∀ x ∈ g.Ω, |lap g.p x| ≤ M ∧ |lap g.q x| ≤ M ∧ |gradSq g.q x| ≤ M ∧
    |K^2 * gradSq f x| ≤ M ∧ |K * lap f x| ≤ M

variable {g : Geometry}
lemma setup (hg : g.Admissible) : Nonempty (Setup g) := by
  have h := domain hg
  obtain ⟨f,hf,hs,he⟩ := h.definer
  obtain ⟨d,hd,hd',hu⟩ := separate hg hf hs
  obtain ⟨K,hK,hb⟩ := wall_factor hg hf he hd
  have hk := zero_lt_one.trans_le hK
  obtain ⟨P,hP⟩ := bound_lap h hg.smooth_p
  obtain ⟨Q,hQ⟩ := bound_lap h hg.smooth_q
  obtain ⟨T,hT⟩ := bound_speed h hg.smooth_q
  obtain ⟨Y,hY⟩ := bound_speed h hf.smooth.contDiffOn
  obtain ⟨Z,hZ⟩ := bound_lap h hf.smooth.contDiffOn
  refine ⟨⟨hg,f,hf,he,d,hd,hd',hu,K,hK,hb,
    max 1 (max P (max Q (max T (max (K^2*Y) (K*Z))))),le_max_left ..,fun x hx => ?_⟩⟩
  have hv : |K^2 * gradSq f x| ≤ K^2 * Y := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg K)]
    exact mul_le_mul_of_nonneg_left (hY _ hx) (sq_nonneg _)
  have hw : |K * lap f x| ≤ K * Z := by
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (hZ _ hx) hk.le
  simp only [le_max_iff]
  exact ⟨.inr (.inl (hP _ hx)),.inr (.inr (.inl (hQ _ hx))),
    .inr (.inr (.inr (.inl (hT _ hx)))),.inr (.inr (.inr (.inr (.inl hv)))),
    .inr (.inr (.inr (.inr (.inr hw))))⟩

namespace Setup
variable (b : Setup g) {h : ℝ}

lemma mpos : 0 < b.M := zero_lt_one.trans_le b.mone
lemma kpos : 0 < b.K := zero_lt_one.trans_le b.large

def C := b.M/b.d + 4*b.M + 1

lemma cpos : 1 ≤ b.C :=
  le_add_of_nonneg_left (add_nonneg (div_nonneg b.mpos.le b.pos.le)
    (mul_nonneg (by norm_num) b.mpos.le))

def width := b.d^2/(10*b.M)

lemma wpos : 0 < b.width := div_pos (sq_pos_of_pos b.pos) (mul_pos (by norm_num) b.mpos)

lemma tiny (hh : h ∈ Ioo 0 b.width) : h * (10*b.M) ≤ b.d^2 :=
  (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<10) b.mpos)).mp hh.2.le

lemma unit (hh : h ∈ Ioo 0 b.width) : h ≤ 1 := by
  have hs := b.tiny hh
  have ht : b.d^2 ≤ 1 := pow_le_one₀ b.pos.le b.one
  linarith only [hs,ht,mul_le_mul_of_nonneg_left b.mone hh.1.le]

end Setup

end Tangential.Wall.Barrier
