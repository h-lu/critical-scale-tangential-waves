module
public import Proofs.Automatic.Inside

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Blowup
variable {S : Set Pt} {r l K : ℝ} {P w : Field} {x : Pt}

lemma smooth_patch {K : Set Pt} (d : Domain S) (hc : IsCompact K) (hi : K ⊆ S)
    (hw : ContDiffOn ℝ ∞ w (closure S)) :
    ∃ u : Field, ContDiff ℝ ∞ u ∧ ∀ p ∈ K, u =ᶠ[𝓝 p] w := by
  obtain ⟨φ,hφ,he⟩ := cut_exists d.opened hc hi
  refine ⟨φ*w,(hφ.times (fun p hp => hw.contDiffAt
    (mem_of_superset (d.opened.mem_nhds hp) subset_closure))).smooth,fun p hp => ?_⟩
  filter_upwards [he p hp] with z hz
  simp [hz]

lemma move_dist (x z : Pt) (hl : 0 < l) :
    dist (Blowup.move x l z) x = l*‖z‖ := by
  rw [dist_eq_norm,Blowup.move,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hl]

lemma State.rescale (s : State S r P w) (hl : 0 < l) (hr : 2*l ≤ r)
    (hi : Metric.closedBall x (2*l) ⊆ S) (hk : 0 < K)
    (hb : ∀ y ∈ Metric.closedBall x (2*l), P y ≤ K) :
    ∃ u : Field, ContDiff ℝ ∞ u ∧ (∀ p : Pt, ‖p‖ ≤ 2 → u p = w (Blowup.move x l p)) ∧
      ∀ p : Pt, ‖p‖ ≤ 2 → |u p| ≤ 1 ∧ |lap u p| ≤ K+1 := by
  obtain ⟨f,hf,he⟩ := smooth_patch s.dom (isCompact_closedBall _ _) hi s.smooth
  have hx (p : Pt) (hp : ‖p‖ ≤ 2) : Blowup.move x l p ∈ Metric.closedBall x (2*l) := by
    rw [Metric.mem_closedBall,move_dist _ _ hl,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp hl.le
  refine ⟨lens x l f,lens_smooth hf x l,fun p hp => (he _ (hx p hp)).eq_of_nhds,
    fun p hp => ?_⟩
  let y := Blowup.move x l p
  have hy : y ∈ Metric.closedBall x (2*l) := hx p hp
  have hz := subset_closure (hi hy)
  have hw := s.pos _ hz
  have hu := s.unit _ hz
  have hv := s.nonneg _ hz
  have hv' := hb y hy
  rw [lens_lap (c2 hf),Pi.smul_apply,smul_eq_mul,lens,lens,Function.comp_apply,Function.comp_apply,
    (he y hy).eq_of_nhds,local_lap (he y hy),abs_of_pos hw,abs_mul,abs_of_nonneg (sq_nonneg l)]
  refine ⟨hu,?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (by linarith : l ≤ r) 2)
    (abs_nonneg (lap w y))).trans
  rw [← abs_of_nonneg (sq_nonneg r),← abs_mul,s.pde y (hi hy),abs_mul,abs_of_pos hw]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (abs_le.mpr
    ⟨by linarith only [hu,hv,hk],by linarith only [hw,hv']⟩)

end Tangential.Wall.Automatic
