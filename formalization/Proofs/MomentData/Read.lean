module
public import Proofs.MomentData.Project

/-! The two physical Cauchy coordinates are continuous along the extracted mode subsequence. -/
@[expose] public noncomputable section
namespace Tangential.MomentData
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize MomentFlux TubeMeasure Reflection TubeWeak TubeSource Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {A θ Y : ℕ → ℝ} {F : ℕ → Field} {w : Double} {W : ℕ → Double}
  {P : ℝ → Field}


structure Convergence (g : Geometry) (h : ℝ) (u R : Field)
    (θ A : ℕ → ℝ) (η a : ℝ) (W : ℕ → Double) (w : Double)
    (F : ℕ → Field) (f : Field) : Prop where
  solution : g.Solution h u
  strong : Strong g F f
  param : Tendsto θ atTop (𝓝 η)
  values : Tendsto A atTop (𝓝 a)
  terms : ∀ i, ClassicalMode g h R (pot g h u (A i)) (θ i) (W i) (F i)
  limit : ClassicalMode g h R (pot g h u a) η w f

namespace Convergence
variable (k : Convergence g h u R θ A η a W w F f)
include k

lemma track (hr : TubeLap.Profile g h r) :
    Track g.ell h (fun i => g.projected h r (F i)) (fun i => speed g h R r (F i) (θ i))
      (fun i => load g h R r u (F i) (θ i) (A i))
      (g.projected h r f) (speed g h R r f η) (load g h R r u f η a) :=
  let b := k.limit.setup
  ⟨b.geo.length,b.pos,k.strong.project b hr,velocity_size b hr k.strong k.param,
    load_size b k.solution hr k.strong k.param k.values,fun i => (k.terms i).identity r hr,
    k.limit.identity r hr⟩

variable (hY : ∀ i, Y i ∈ Icc 0 g.ell) (hy : Tendsto Y atTop (𝓝 y))
include hY hy

lemma point (hr : TubeLap.Profile g h r) :
    Tendsto (fun i => g.projected h r (F i) (Y i)) atTop (𝓝 (g.projected h r f y)) :=
  (k.track hr).value hY hy

lemma slope (hr : TubeLap.Profile g h r) :
    Tendsto (fun i => deriv (g.projected h r (F i)) (Y i)) atTop
      (𝓝 (deriv (g.projected h r f) y)) := by
  let b := k.limit.setup
  apply (k.track hr).derivative hY hy
  exact ((PairLimit.left_limit k.param).mul (k.point hY hy (hr.velocity b))).add
    ((PairLimit.right_limit k.param).mul
      (k.point hY hy (moving b ((moving b hr).velocity b))))

theorem data :
    Tendsto (fun i => g.pData h R (F i) (θ i) (Y i)) atTop (𝓝 (g.pData h R f η y)) := by
  have hr := TubeLap.base k.limit.setup
  exact (k.point hY hy hr).prodMk_nhds
    (((k.slope hY hy hr).const_mul h).sub (((k.param.const_mul 2).mul_const h).mul
      (k.point hY hy hr.x)))

end Convergence

end Tangential.MomentData
