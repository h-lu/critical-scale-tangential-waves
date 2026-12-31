module
public import Proofs.PhaseProjection.Center

/-! At the origin, differentiating the angular flow rotates the direction of variation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

lemma axis_line (hu : Regular g c u) (hp : center y ∈ band g c) (q : Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => u (center y + r • q) s) (step q u (center y) s) 0 :=
  PhaseSection.line hu.family hp q s

lemma normal_step (hu : Regular g c u) (hp : p ∈ band g c) (q : Point) :
    step q (dn u) p = deriv (step q u p) :=
  (hu.family.normal.next hu.family.param hu.family.d.param q).unique hp

lemma normal_twice (hu : Regular g c u) (hp : p ∈ band g c) (q : Point) :
    step q (dn (dn u)) p = deriv (deriv (step q u p)) := by
  rw [normal_step hu.normal hp,normal_step hu hp]

lemma slow_step (hu : Regular g c u) (hp : center y ∈ band g c)
    (hz : ∀ y, step q u (center y) = 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ => slowD u (center y + r • q) s) 0 0 := by
  have he := PhaseBracket.commute hu.family hp
    (differentiableAt_const PhaseOrbit.slow) q s
  change step q (slowD u) (center y) s = slowD (step q u) (center y) s + _ at he
  rw [slow_center (hu.next q) hz hp,fderiv_const_apply,zero_apply] at he
  have hd := PhaseSection.line (hu.family.next PhaseOrbit.slow) hp q s
  change HasDerivAt _ (step q (slowD u) (center y) s) _ at hd
  rw [he,Pi.zero_apply,show step (0:Point) u (center y) s = 0 from map_zero _,zero_add] at hd
  exact hd

lemma turning (hu : Regular g c u) (hk : PhaseScale.Freq g c k) (hp : center y ∈ band g c)
    (q : Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => k (center y + r • q) * theta u (center y + r • q) s)
      (k (center y) * step (vector q) u (center y) s) 0 := by
  have he := PhaseBracket.commute hu.family hp angularMap.differentiableAt q s
  rw [ContinuousLinearMap.fderiv] at he
  change step q (theta u) (center y) s =
    theta (step q u) (center y) s + step (vector q) u (center y) s at he
  rw [zero_turn,Pi.zero_apply,zero_add] at he
  have hd : HasDerivAt (fun r : ℝ => center y + r • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add (center y)
  have hf : DifferentiableAt ℝ k (center y + (0:ℝ) • q) := by
    rw [zero_smul,add_zero]
    exact (hk.smooth _ hp).differentiableAt (by simp)
  have hh := (hf.hasFDerivAt.comp_hasDerivAt _ hd).fun_mul (axis_line hu.angular hp q s)
  simpa only [Function.comp_apply,zero_smul,add_zero,zero_turn,Pi.zero_apply,mul_zero,
    zero_add,he] using hh

lemma turn_x (hu : Regular g c u) (hk : PhaseScale.Freq g c k) (hp : center y ∈ band g c)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => k (center y + r • ex) * theta u (center y + r • ex) s)
      (k (center y) * step ey u (center y) s) 0 := by
  rw [← show vector ex = ey by simp [vector,ex,ey,rot]]
  exact turning hu hk hp ex s

lemma turn_y (hu : Regular g c u) (hk : PhaseScale.Freq g c k) (hp : center y ∈ band g c)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => k (center y + r • ey) * theta u (center y + r • ey) s)
      (k (center y) * -step ex u (center y) s) 0 := by
  have hh := turning hu hk hp ey s
  rw [show vector ey = -ex by simp [vector,ex,ey,rot],step,map_neg] at hh
  exact hh

end Tangential.PhaseProjection
