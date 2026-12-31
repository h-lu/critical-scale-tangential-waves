module
public import Proofs.Decay.Profile

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
namespace Weight

variable {g : Geometry} (b : Weight g) {h D L : ℝ}

def shield (h D : ℝ) : Field := D • (profile h ∘ b.f)

lemma smooth_shield (h D : ℝ) : ContDiffOn ℝ ∞ (b.shield h D) g.closed :=
  ((profile_smooth h).comp_contDiffOn b.smooth).const_smul D

lemma neumann (hg : g.Admissible) (h D : ℝ) : Neumann g.Ω (b.shield h D) :=
  (domain hg).neumann_mul D
    (classical_of_smooth ((profile_smooth h).comp_contDiffOn b.smooth))
    (normal_comp (domain hg) (classical_of_smooth b.smooth) b.boundary _)

lemma nonnegative (h : ℝ) (hD : 0 < D) (x : Pt) : 0 ≤ b.shield h D x :=
  (mul_pos hD (profile_pos h _)).le

lemma lap_le (hg : g.Admissible) (hh : 0 < h) (hu : h ≤ 1) (hD : 0 < D)
    (x : Pt) (hx : x ∈ g.Ω) : h^2 * lap (b.shield h D) x ≤ b.K * b.shield h D x := by
  have hs := Setup.at_two b.smooth hg hx
  rw [shield,lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    lap_comp hs (profile_diff h) (profile_second h),mul_left_comm (h^2),mul_left_comm b.K]
  apply mul_le_mul_of_nonneg_left _ hD.le
  exact (profile_bound hh hu (by unfold gradSq;positivity)).trans
    (mul_le_mul_of_nonneg_right (b.bound _ hx) (profile_pos ..).le)

lemma tail (hh : 0 < h) (hD : 0 < D) (x : Pt) (hx : x ∈ g.closed) :
    b.shield h D x ≤ D*Real.exp (-b.a*g.distCurve x/h) := by
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div,neg_le_neg_iff]
  apply (div_le_div_of_nonneg_right (b.lower _ hx) hh.le).trans
  simpa only [abs_div,abs_of_pos hh] using abs_le_R 1 (b.f x/h)

lemma near (hh : 0 < h) {B : ℝ} (hB : 0 < B) (x : Pt) (hx : x ∈ g.closed)
    (ht : |g.q x|/h ≤ L) : B ≤ b.shield h (B*Real.exp (L+1)) x := by
  have hl : R 1 (b.f x/h) ≤ L+1 := by
    have hc := R_le one_pos (b.f x/h)
    rw [abs_div,abs_of_pos hh] at hc
    exact hc.trans (add_le_add ((div_le_div_of_nonneg_right (b.upper _ hx) hh.le).trans ht) le_rfl)
  change B ≤ B*Real.exp (L+1)*Real.exp (-R 1 (b.f x/h))
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right hB.le (Real.one_le_exp_iff.mpr (by linarith only [hl]))

end Weight

end Tangential.Wall.Decay
