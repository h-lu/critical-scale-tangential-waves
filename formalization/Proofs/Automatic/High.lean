module
public import Proofs.Automatic.Scale

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {r l K : ℝ} {P w u : Field} {x : Pt}

def fraction (K : ℝ) := 1/(8*(K+4))

lemma fraction_pos (hk : 0 < K) : 0 < fraction K := by unfold fraction; positivity
lemma fraction_lt (hk : 0 < K) : fraction K < 1 := by
  unfold fraction
  rw [div_lt_one (by positivity)]
  linarith

lemma high_value (hk : 0 < K) (hu : ContDiff ℝ ∞ u) (hx : 1/2 ≤ u 0)
    (hb : ∀ p : Pt, ‖p‖ ≤ 2 → |u p| ≤ 1 ∧ |lap u p| ≤ K+1) :
    ∀ y : Pt, ‖y‖ ≤ fraction K → 1/4 ≤ u y := by
  have hi (p : Pt) (hp : p ∈ square 0 1) (z : Pt) (hz : z ∈ square p 1) : ‖z‖ ≤ 2 := by
    rw [← dist_zero_right]
    linarith only [dist_triangle z p 0,Layer.Model.dist_square hp,Layer.Model.dist_square hz]
  intro y hy
  have ht : dist 0 y < 1 := by rw [dist_zero_left];exact hy.trans_lt (fraction_lt hk)
  have hl : dist (u 0) (u y) ≤ ((K+4)+(K+4))*dist 0 y := by
    apply square_lip (hu.differentiable (by simp)) (by positivity) _ ht
    intro p hp
    have ha : Uniform (square p 1) u 1 := fun z hz => (hb _ (hi p hp z hz)).1
    have hg : Uniform (square p 1) (lap u) (K+1) := fun z hz => (hb _ (hi p hp z hz)).2
    rw [show K+4 = 2*1+(K+1)+1 by ring]
    exact ⟨local_dx_bound (c2 hu) zero_le_one (by positivity) ha hg,
      local_dy_bound (c2 hu) zero_le_one (by positivity) ha hg⟩
  rw [dist_zero_left,Real.dist_eq] at hl
  have hc : (K+4+(K+4))*fraction K = 1/4 := by
    rw [fraction]
    field_simp
    ring
  linarith only [hx,(le_abs_self _).trans hl,
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ K+4+(K+4)),hc]

lemma State.high_ball (s : State S r P w) (hl : 0 < l) (hr : 2*l ≤ r)
    (hi : Metric.closedBall x (2*l) ⊆ S) (hk : 0 < K)
    (hb : ∀ y ∈ Metric.closedBall x (2*l), P y ≤ K) (hx : 1/2 ≤ w x) :
    ∀ y ∈ Metric.closedBall x (fraction K*l), 1/4 ≤ w y := by
  obtain ⟨u,hu,he,h⟩ := s.rescale hl hr hi hk hb
  have hu' : 1/2 ≤ u 0 := by rw [he 0 (by simp)];simpa [Blowup.move] using hx
  intro y hy
  let p := l⁻¹ • (y-x)
  have hp : ‖p‖ ≤ fraction K := by
    rw [show p = l⁻¹ • (y-x) from rfl,plant_norm hl,div_le_iff₀ hl]
    exact Metric.mem_closedBall.mp hy
  have hv := high_value hk hu hu' h p hp
  rwa [he p (hp.trans (by linarith [fraction_lt hk])),Blowup.move,
    smul_inv_smul₀ hl.ne',add_sub_cancel] at hv

end Tangential.Wall.Automatic
