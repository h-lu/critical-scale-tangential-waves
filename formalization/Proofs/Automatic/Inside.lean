module
public import Proofs.Automatic.Tilt

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {r : ℝ} {P w : Field} {z : Pt}

lemma State.lower_lap (s : State S r P w) {x : Pt} (hx : x ∈ S) :
    -1 ≤ r^2 * lap w x := by
  rw [s.pde x hx,sub_mul,← sq]
  have hy := subset_closure hx
  linarith only [mul_nonneg (s.nonneg x hy) (s.pos x hy).le,
    pow_le_one₀ (s.pos x hy).le (s.unit x hy) (n:=2)]

namespace Collar
variable (b : Collar S)

lemma push (s : State S r P w) (hr : r ≤ b.small) (hz : z ∈ closure S) (hw : w z = 1) :
    ∃ x ∈ closure S, w x ≥ 1/2 ∧ b.f x ≤ -b.width*r := by
  rcases le_or_gt (b.f z) (-b.width*r) with he|he
  · exact ⟨z,hz,by rw [hw];norm_num,he⟩
  let K := closure S ∩ {x | -b.width*r ≤ b.f x}
  have hk : IsCompact K :=
    s.dom.compact.inter_right (isClosed_le continuous_const b.sign.smooth.continuous)
  have hK : z ∈ K := ⟨hz,he.le⟩
  have hc : ContinuousOn (w-b.tilt r) K :=
    (s.continuous.mono inter_subset_left).sub (b.tilt_reg r).continuous.continuousOn
  obtain ⟨x,⟨hx,ht⟩,hm⟩ := hk.exists_isMaxOn ⟨z,hK⟩ hc
  have hh : w z - b.tilt r z ≤ w x - b.tilt r x := hm hK
  refine ⟨x,hx,by linarith only [hw,hh,(b.tilt_size s.radius hx ht).1,
    (b.tilt_size s.radius hz he.le).2],?_⟩
  by_contra! hi
  have hu : IsLocalMaxOn (w-b.tilt r) (closure S) x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (b.sign.smooth.continuous.continuousAt (le_mem_nhds hi))] with y hy hy'
    exact hm ⟨hy,hy'⟩
  by_cases hm' : x ∈ S
  · have hN := mem_of_superset (s.dom.opened.mem_nhds hm') subset_closure
    have hc' : ContinuousAt (w-b.tilt r) x :=
      (s.reg hm').continuousAt.sub (b.tilt_reg r).continuous.continuousAt
    have hl := lap_nonpos hc' (hu.isLocalMax hN)
    rw [lap_sub ((s.reg hm').of_le (by simp)) (c2 (b.tilt_reg r)).contDiffAt] at hl
    linarith only [s.lower_lap hm',b.tilt_strict s.radius hr hm' ht,
      mul_le_mul_of_nonneg_left (sub_nonpos.mp hl) (sq_nonneg r)]
  have hfr : x ∈ frontier S := ⟨hx,fun h => hm' (interior_subset h)⟩
  exact (b.tilt_out s.radius hfr).not_ge
    (outward_max s hfr (b.defines x hfr) (b.tilt_reg r) hu)

def depth := b.width / (2*b.B)

lemma dp : 0 < b.depth := div_pos b.wp (mul_pos two_pos b.bp)
lemma du : b.depth ≤ 1 := by
  rw [depth,div_le_one (mul_pos two_pos b.bp)]
  exact (min_le_left ..).trans (by linarith only [b.large])

lemma high (s : State S r P w) (hr : r ≤ b.small) (hz : z ∈ closure S) (hw : w z = 1) :
    ∃ x, 1/2 ≤ w x ∧ Metric.closedBall x (b.depth*r) ⊆ S := by
  obtain ⟨x,hx,hh,hf⟩ := b.push s hr hz hw
  refine ⟨x,hh,fun y hy => (b.inside y).mpr ?_⟩
  have ht := Metric.mem_closedBall.mp hy
  have hu : dist y x ≤ 1 :=
    ht.trans ((mul_le_of_le_one_left s.radius.le b.du).trans (hr.trans (min_le_left ..)))
  have hk : b.B*(b.depth*r) = b.width*r/2 := by
    have hB := b.bp
    rw [depth]
    field_simp
  linarith only [b.lip x hx y hu,mul_le_mul_of_nonneg_left ht b.bp.le,hk,hf,mul_pos b.wp s.radius]

end Collar

end Tangential.Wall.Automatic
