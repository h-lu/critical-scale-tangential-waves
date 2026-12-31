module
public import Proofs.Barrier.Terms

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma charge_small {K t d h : ℝ} (hd : 0 < d) (hk : 1 ≤ K) (hh : 0 < h) (ht : t ≤ -d) :
    charge d K h t ≤ h/4 := by
  have hr : d ≤ K*(-t) := by
    have hu : d ≤ -t := by linarith
    exact hu.trans (le_mul_of_one_le_left (hd.le.trans hu) hk)
  have hr' : d ≤ h * Real.exp (-(K*t/h)) := by
    rw [← div_le_iff₀' hh]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← neg_div,← mul_neg]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right hr hh.le) zero_le_one
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hr'
  unfold charge
  linarith only [hr']

namespace Setup
variable {g : Geometry} (b : Setup g) {h : ℝ} {x : Pt}

lemma force (hx : x ∈ g.Ω) (hq : |g.q x| ≤ b.d) (hX : b.X h x ≤ 3*b.d) :
    4*b.d^2 ≤ b.N h x := by
  have hd := b.pos
  have ht : 0 < b.X h x := R_pos b.pos _
  have hn := (b.near _ hx hq).1
  rw [N,div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht _)]
  calc
    _ ≤ 4*b.d^2 * (3*b.d)^3 := by gcongr
    _ ≤ b.d^2 * (128*b.d^3) := by linarith only [pow_pos hd 5]
    _ ≤ _ := by gcongr

lemma near_lower (hh : h ∈ Ioo 0 b.width) (hx : x ∈ g.Ω) (hq : |g.q x| ≤ b.d) :
    2*b.d^2 + |b.L h x| + |b.G h x| ≤ b.d * b.X h x + b.N h x := by
  have he : b.E h x ≤ h/4 := charge_small b.pos b.large hh.1 (b.near _ hx hq).2
  have hv := (b.g_le hh hx).trans (mul_le_mul_of_nonneg_right he
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b.mpos.le))
  have hu := b.l_le hh.1 hx
  have ht := b.tiny hh
  rcases le_total (b.X h x) (3*b.d) with ha|ha
  · have hl := mul_nonneg b.pos.le (show 0 ≤ b.X h x from (R_pos b.pos _).le)
    linarith only [ht,hu,hv,hl,b.force hx hq ha,sq_nonneg b.d]
  · linarith only [ht,hu,hv,mul_le_mul_of_nonneg_left ha b.pos.le,(b.n_mem h hx).1,sq_nonneg b.d]

lemma g_coarse (hh : h ∈ Ioo 0 b.width) (hx : x ∈ g.Ω) : |b.G h x| ≤ b.M := by
  have he : b.E h x ≤ 1/2 := by linarith only [(b.charge_mem hh.1 (subset_closure hx)).2,b.one]
  refine (b.g_le hh hx).trans ?_
  calc
    _ ≤ (1/2)*(2*b.M) := mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num) b.mpos.le)
    _ = _ := by ring

lemma l_coarse (hh : h ∈ Ioo 0 b.width) (hx : x ∈ g.Ω) : |b.L h x| ≤ 2*b.M := by
  exact (b.l_le hh.1 hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (b.unit hh)) b.mpos.le)

lemma far_lower (hh : h ∈ Ioo 0 b.width) (hx : x ∈ g.Ω) (hq : b.d ≤ |g.q x|) :
    2*b.d^2 + |b.L h x| + |b.G h x| ≤ b.d * b.X h x + b.N h x := by
  have hu : b.d/h ≤ b.X h x := by
    refine le_trans (div_le_div_of_nonneg_right hq hh.1.le) ?_
    simpa only [X,abs_div,abs_of_pos hh.1] using abs_le_R b.d (g.q x/h)
  have hd : 10*b.M ≤ b.d * (b.d/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh.1,mul_comm _ h,← sq]
    exact b.tiny hh
  have hs := hd.trans (mul_le_mul_of_nonneg_left hu b.pos.le)
  linarith only [hs,b.g_coarse hh hx,b.l_coarse hh hx,(b.n_mem h hx).1,
    show b.d^2 ≤ 1 from pow_le_one₀ b.pos.le b.one,b.mone]

end Setup

end Tangential.Wall.Barrier
