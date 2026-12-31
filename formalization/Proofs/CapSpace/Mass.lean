module
public import Proofs.CapSpace.Line
public import Proofs.PhaseMass.Taylor

/-! Strong L² smoothness of rapidly decreasing sections, including the evaluation of all directional derivatives. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set E} {F : E → Line} {z : E}

def lift (F : E → Line) : E → H := pack ∘ F

variable (hf : Family V F) (hz : z ∈ V)
include hf hz

lemma taylor :
    ∃ B > 0, ∀ᶠ w in 𝓝 z, ∀ s,
      |F w s - F z s - step (w-z) F z s| ≤ B * ‖w-z‖^2 * weight s := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.opened.mem_nhds hz)
  obtain ⟨B,hB,hb⟩ := PhaseJoint.compact hf (isCompact_closedBall z r) hr' 2 one_pos
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds z hr] with w hw s
  have hc := (convex_closedBall z r).prod (convex_singleton s)
  have hh := PhaseMass.quadratic (F:=Function.uncurry F) hc
    (fun x hx => PhaseJoint.smoothAt hf (hr' hx.1) x.2)
    (show 0 ≤ B * exp (-1*|s|) by positivity)
    (by
      rintro ⟨x,t⟩ ⟨hx,rfl⟩
      rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
      exact hb x hx _)
    (p:=(z,s)) ⟨Metric.mem_closedBall_self hr.le,rfl⟩
    (q:=(w,s)) ⟨hw,rfl⟩
  rw [Prod.mk_sub_mk,sub_self,PhaseJoint.direction hf (z:=(z,s)) hz] at hh
  rw [mul_right_comm B]
  simpa only [PhaseJoint.dir,zero_smul,add_zero,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _),Real.norm_eq_abs] using! hh

def differential : E →L[ℝ] H := LinearMap.toContinuousLinearMap {
  toFun := fun w => pack (step w F z)
  map_add' := fun v w => by
    change pack _ = pack _ + pack _
    rw [← add (PhaseLine.square (hf.next v).param hz) (PhaseLine.square (hf.next w).param hz)]
    exact congrArg pack (funext fun s => map_add (fderiv ℝ (fun y => F y s) z) v w)
  map_smul' := fun a w => by
    change pack _ = a • pack _
    rw [← smul (PhaseLine.square (hf.next w).param hz)]
    exact congrArg pack (funext fun s => map_smul (fderiv ℝ (fun y => F y s) z) a w)
}

lemma strong : HasFDerivAt (lift F) (differential hf hz) z := by
  obtain ⟨B,hB,hb⟩ := taylor hf hz
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ q in 𝓝 z, B*‖pack weight‖*‖q-z‖ ≤ ε :=
    (show ContinuousAt (fun q => B*‖pack weight‖*‖q-z‖) z by fun_prop).eventually
      (ge_mem_nhds (by simpa using hε))
  filter_upwards [hb,he,hf.opened.mem_nhds hz] with q hq ht hq'
  have hx := PhaseLine.square hf.param hq'
  have hy := PhaseLine.square hf.param hz
  have hd := PhaseLine.square (hf.next (q-z)).param hz
  change ‖pack (F q)-pack (F z)-pack (step (q-z) F z)‖ ≤ _
  rw [← sub hx hy,← sub (hx.sub hy) hd]
  refine (bound ((hx.sub hy).sub hd) (show 0 ≤ B*‖q-z‖^2 by positivity) hq).trans ?_
  rw [show B*‖q-z‖^2*‖pack weight‖ = B*‖pack weight‖*‖q-z‖*‖q-z‖ by ring]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

lemma derivative (w : E) : fderiv ℝ (lift F) z w = pack (step w F z) := by
  rw [(strong hf hz).fderiv]
  rfl

omit hz in
theorem regular : ContDiffOn ℝ ∞ (lift F) V := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (strong hf hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hf.opened,contDiffOn_clm_apply]
    exact ⟨fun _ hp => (strong hf hp).differentiableAt.differentiableWithinAt,
      by simp,fun v => (ih (hf.next v)).congr fun _ hp => derivative hf hp v⟩

end Tangential.CapSpace
