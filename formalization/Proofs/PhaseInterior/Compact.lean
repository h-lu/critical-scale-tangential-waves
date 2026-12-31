module
public import Proofs.PhaseDefect.Equation

/-! A smooth correction with fixed compact normal support is a rapidly decreasing parameter family. -/
@[expose] public noncomputable section
namespace Tangential.PhaseInterior
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseOrbit
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

def Local (U : Set Point) (R : ℝ) (u : Data) :=
  (∀ p ∈ U, ∀ s, ContDiffAt ℝ ∞ (Function.uncurry u) (p,s)) ∧
    ∀ p ∈ U, ∀ s, R < |s| → u p s = 0

variable (ho : IsOpen U) (h : Local U R u)
include ho h

lemma Local.fast : Fast U u := by
  intro p hp a ha
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  have hc : ContinuousOn (fun z : Point × ℝ => exp (a*|z.2|)*u z.1 z.2)
      (Metric.closedBall p r ×ˢ Icc (-R) R) := by
    intro z hz
    exact ((show ContinuousAt (fun z : Point × ℝ => exp (a*|z.2|)) z by fun_prop).mul
      (h.1 _ (hb hz.1) z.2).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq s
  rcases le_or_gt |s| R with hs|hs
  · have hh := hB (q,s) ⟨hq,abs_le.mp hs⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] at hh
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact hh.trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [h.2 q (hb hq) s hs,abs_zero]
  positivity

lemma Local.partial (v : Point) : Local U R (step v u) := by
  constructor
  · intro p hp s
    have hh := ((h.1 p hp s).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=(v,(0:ℝ))))
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hp)] with z hz
    have hd := (h.1 _ hz z.2).differentiableAt (by simp)
    have he := hd.hasFDerivAt.comp z.1
      ((hasFDerivAt_id z.1 (𝕜:=ℝ)).prodMk (hasFDerivAt_const z.2 z.1 (𝕜:=ℝ)))
    exact DFunLike.congr_fun he.fderiv v
  intro p hp s hs
  have he : (fun q => u q s) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    by filter_upwards [ho.mem_nhds hp] with q hq using h.2 q hq s hs
  simp [step,he.fderiv_eq]

lemma Local.param : Param U u := by
  intro n
  induction n generalizing u with
  | zero =>
    refine ⟨ho,fun p hp s => ?_,fun z hz =>
      (h.1 _ hz.1 z.2).continuousAt.continuousWithinAt,h.fast ho⟩
    exact (h.1 p hp s).comp p (f:=fun q => (q,s)) (by fun_prop)
  | succ n ih => exact ⟨ih h,fun v => ih (h.partial ho v)⟩

omit ho in
lemma Local.normal (hp : p ∈ U) (s : ℝ) :
    HasDerivAt (u p) (dn u p s) s := by
  have hd : DifferentiableAt ℝ (u p) s :=
    ((h.1 _ hp s).comp s (f:=fun y => (p,y)) (by fun_prop)).differentiableAt (by simp)
  exact hd.hasDerivAt

lemma Local.next : Local U R (dn u) := by
  constructor
  · intro p hp s
    have hh := ((h.1 p hp s).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=((0:Point),(1:ℝ))))
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hp)] with z hz
    have hd := (h.1 _ hz z.2).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  intro p hp s hs
  have he : u p =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_abs.continuousAt (x:=s)).eventually (lt_mem_nhds hs)]
      with t ht using h.2 p hp t ht
  simp [dn,he.deriv_eq]

lemma Local.family : Family U u := by
  intro n
  induction n generalizing u with
  | zero => exact h.param ho
  | succ n ih => exact ⟨ih h,fun _ hp => h.normal hp,ih (h.next ho)⟩

end Tangential.PhaseInterior
