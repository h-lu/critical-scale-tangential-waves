module
public import Proofs.CylQuasi.Compression

/-! Smooth longitudinal test functions on the moving circle. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


structure Cycle (T : ℝ) (q : Line) : Prop where
  reg : ContDiff ℝ ∞ q
  per : Function.Periodic q T

namespace Cycle
lemma one (T : ℝ) : Cycle T 1 := ⟨contDiff_const,fun _ => rfl⟩
lemma zero (T : ℝ) : Cycle T 0 := ⟨contDiff_const,fun _ => rfl⟩
lemma diff (h : Cycle T q) : Differentiable ℝ q := h.reg.differentiable (by simp)
lemma der (h : Cycle T q) : Cycle T (deriv q) := by
  refine ⟨(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (∞+1) q from h.reg)).2.2,?_⟩
  have hp : Period (transverse q) T := funext fun x => h.per x.2
  exact fun y => congrFun (hp.dy (h.diff.comp differentiable_snd)) (0,y)
lemma mul (h : Cycle T q) (a : Cycle T p) : Cycle T (q*p) :=
  ⟨h.reg.mul a.reg,fun t => congrArg₂ (·*·) (h.per t) (a.per t)⟩
lemma sub (h : Cycle T q) (a : Cycle T p) : Cycle T (q-p) :=
  ⟨h.reg.sub a.reg,fun t => congrArg₂ (·-·) (h.per t) (a.per t)⟩
lemma scale (h : Cycle T q) (a : ℝ) : Cycle T (a • q) :=
  ⟨h.reg.const_smul a,fun t => congrArg (a • ·) (h.per t)⟩
lemma smooth (h : Cycle T q) : Smooth T (transverse q) :=
  ⟨h.reg.comp contDiff_snd,funext fun x => h.per x.2⟩
lemma bound (h : Cycle T q) (ht : 0 < T) : ∃ C : ℝ, ∀ t, |q t| ≤ C :=
  periodic_bound ht h.reg.continuous h.per
lemma weighted (h : Cycle T q) (ht : 0 < T) (hf : L2Cell (some T) f) :
    L2Cell (some T) (transverse q*f) := by
  obtain ⟨C,hC⟩ := h.bound ht
  refine (hf.const_mul C).mono
    (h.smooth.reg.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,Pi.mul_apply,transverse,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self _)) (abs_nonneg _)

end Cycle

lemma twist_cycle (z : CylPath.Path d h ρ I) : Cycle (g.ell/h) (twist d h ρ I) := by
  constructor
  · have hs (y : ℝ) : ContDiffAt ℝ ∞ (d.K h) (ρ,h*y,I) := d.speed.smooth 0 z.pos
      (show (ρ,h*y,I) ∈ kRange I₀ from ⟨z.slope,z.act⟩)
    have he (y : ℝ) : twist d h ρ I y = 2*I*fderiv ℝ (d.K h) (ρ,h*y,I) (0,0,1) := by
      rw [twist,PhasePath.freqDer_apply ((hs y).differentiableAt (by simp))]
    rw [show twist d h ρ I = _ from funext he]
    exact contDiff_iff_contDiffAt.mpr fun y => contDiffAt_const.mul
      ((((hs y).fderiv_right (m:=∞) (by simp)).comp y (f:=fun t => (ρ,h*t,I))
        (by fun_prop)).clm_apply contDiffAt_const)
  intro t
  simp only [twist,PhasePath.freqDer,slide g z.pos,d.periodK]

end Tangential.CylReturn
