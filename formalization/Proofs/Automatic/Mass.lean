module
public import Proofs.Automatic.Capacity

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {w P φ : Field} {r R D ε c : ℝ} {x : Pt}

def Core (S : Set Pt) (r : ℝ) (w : Field) (x : Pt) (c : ℝ) :=
  c*r^2 ≤ ∫ y in S ∩ Metric.closedBall x r, w y^3

lemma TestAt.sq_int (h : TestAt x r R D ε φ) : Integrable (fun y => φ y ^ 2) :=
  (h.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (by simp only [sq];exact h.compact.mul_right (f':=φ))

lemma TestAt.mass_domain (h : TestAt x r R D ε φ) (S : Set Pt) :
    (∫ y in S, φ y^2) ≤ D*r^2 :=
  (setIntegral_le_integral h.sq_int (Eventually.of_forall fun y => sq_nonneg (φ y))).trans h.mass

namespace State
variable (s : State S r P w)
include s

lemma cubic_int : IntegrableOn (fun y => w y^3) S := s.dom.integrable_cont (s.continuous.pow 3)

lemma cubic_nonneg : 0 ≤ᵐ[volume.restrict S] fun y => w y^3 := by
  filter_upwards [ae_restrict_mem s.dom.opened.measurableSet] with y hy
  exact (pow_pos (s.pos y (subset_closure hy)) 3).le

lemma term_int (h : TestAt x r R D ε φ) (n : ℕ) :
    IntegrableOn (fun y => w y^n * φ y^2) S :=
  s.dom.integrable_cont ((s.continuous.pow n).mul (h.smooth.continuous.continuousOn.pow 2))

lemma test_cubic (h : TestAt x r R D ε φ) (hk : Core S r w x c) :
    c*r^2 ≤ ∫ y in S, w y^3 * φ y^2 := by
  apply le_trans hk
  have hi : 0 ≤ᵐ[volume.restrict S] (fun y => w y^3 * φ y^2) :=
    s.cubic_nonneg.mono fun y hy => mul_nonneg hy (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set (s.term_int h 3) hi
    (Eventually.of_forall fun _ => @inter_subset_left _ S (Metric.closedBall x r) _))
  apply setIntegral_congr_fun (s.dom.opened.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
  intro y hy
  dsimp only
  rw [h.inside y (Metric.mem_closedBall.mp hy.2),one_pow,mul_one]

lemma test_mass (h : TestAt x r R D ε φ) (hk : Core S r w x c) :
    c*r^2 ≤ sqMass S (φ*w) ∧ sqMass S (φ*w) ≤ D*r^2 := by
  have hi := (smooth_form s.dom (h.smooth.contDiffOn.mul s.smooth)).2.1.integrable_sq
  constructor
  · refine (s.test_cubic h hk).trans (setIntegral_mono_on (s.term_int h 3) hi
      s.dom.opened.measurableSet (fun y hy => ?_))
    change w y^3 * φ y^2 ≤ (φ y*w y)^2
    rw [mul_pow,mul_comm (φ y^2),pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (s.unit _ (subset_closure hy))) (sq_nonneg _)
  refine le_trans (setIntegral_mono_on hi h.sq_int.integrableOn s.dom.opened.measurableSet
    (fun y hy => ?_)) (h.mass_domain S)
  change (φ y*w y)^2 ≤ φ y^2
  have hm := subset_closure hy
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (s.pos _ hm).le (s.unit _ hm))

end State

end Tangential.Wall.Automatic
