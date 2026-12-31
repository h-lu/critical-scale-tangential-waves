module
public import Proofs.Jet.Sum

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {p : Field} {h : ℝ}

structure Chart (g : Geometry) extends Layer.Patch g where
  δ : ℝ
  positive : 0 < δ
  ok : ∀ y t z, 0 ≤ t → t * ‖z‖ ≤ δ → Blowup.move (g.γ y) t z ∈ O

lemma chart_exists (hg : g.Admissible) : Nonempty (Chart g) := by
  obtain ⟨d⟩ := Layer.patch_exists hg
  have hs : g.curve ⊆ d.O := fun x hx => d.band ⟨hx.1,
    (Decay.distance_zero hg hx).trans_le hg.tubular.1.le⟩
  obtain ⟨δ,hd,ht⟩ := hg.compact_curve.exists_cthickening_subset_open d.opened hs
  refine ⟨d,δ,hd,fun y t z ht' hz => ht ?_⟩
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ (hg.gamma y)
  rwa [dist_eq_norm,Blowup.move,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht']

def read (g : Geometry) (p : Field) : Family :=
  fun h y z => ray p (g.γ y) z h

lemma taylor_sum (hp : ContDiff ℝ ∞ p) (g : Geometry) (n : ℕ)
    (hh : 0 < h) (y : ℝ) (z : Pt) :
    taylorWithinEval (ray p (g.γ y) z) n (uIcc 0 h) 0 h =
      partialSum (coeff p g) (n+1) h y z := by
  rw [taylor_within_apply,partialSum,uIcc_of_le hh.le]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh)
    ((ray_smooth hp _ _).of_le (by simp)).contDiffAt (left_mem_Icc.mpr hh.le),coeff,
    smul_eq_mul,sub_zero]
  ring

namespace Chart
variable (b : Chart g)

lemma approx (hp : ContDiff ℝ ∞ p) (n : ℕ) :
    Approx b.δ (n+1) (read g p) (partialSum (coeff p g) (n+1)) := by
  obtain ⟨C,hC,hb⟩ := ray_bound b.geo hp (n+1)
  refine ⟨C,hC,n+1,?_⟩
  filter_upwards [small_one] with h hh y z hz
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hh.1.ne
    ((ray_smooth hp (g.γ y) z).of_le (show (n:ℕ∞ω)+1 ≤ ∞ by simp)).contDiffOn
  rw [uIoo_of_lt hh.1] at ht
  have hx := b.ok y t z ht.1.le ((mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)).trans hz)
  rw [read,← taylor_sum hp g n hh.1,he,sub_zero,mul_comm, mul_div_assoc,abs_mul,abs_pow,
    abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_left (hb _ _ _ (subset_closure (b.inside hx))) (pow_nonneg hh.1.le _)

lemma expands (hp : ContDiff ℝ ∞ p) (n : ℕ) : Expands b.δ n (read g p) :=
  ((b.approx hp n).expands (nice_coeff b.geo hp)).prev

end Chart

end Tangential.Wall.Jet
