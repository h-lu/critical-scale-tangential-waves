module
public import Proofs.PhaseAction.Contract

/-! First and second derivatives of an action pullback on a Cartesian line. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAction
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseUpper PhaseBound PhaseAverage PhaseInterior

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t r : ℝ} {q v : KPoint} {p : Point} {U : Set Point} {K : Speed}
  {H : ℝ → Speed} {n m : ℕ}

def e : Point := (0,0,1,0)
def j : KPoint := (0,0,1)
def axis (p : Point) (x : ℝ) : Point := (p.1,p.2.1,x,p.2.2.2)
def horizontal (v : KPoint) : Point := (v.1,v.2.1,0)

lemma axis_deriv (p : Point) (x : ℝ) : HasDerivAt (axis p) e x :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)))

lemma speed_deriv (p : Point) :
    HasDerivAt (toSpeed ∘ axis p) (p.2.2.1 • j) p.2.2.1 := by
  have hh : HasDerivAt (fun x : ℝ => (x*x+p.2.2.2*p.2.2.2)/2) p.2.2.1 p.2.2.1 := by
    convert (((hasDerivAt_id' p.2.2.1).mul (hasDerivAt_id' _)).add_const
      (p.2.2.2*p.2.2.2)).div_const 2 using 1
    ring
  simp only [j,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero]
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hh)

lemma pull_d (hk : ContDiffAt ℝ ∞ K (toSpeed p)) :
    HasDerivAt ((K ∘ toSpeed) ∘ axis p) (p.2.2.1 * dir j K (toSpeed p)) p.2.2.1 := by
  have hd : DifferentiableAt ℝ K ((toSpeed ∘ axis p) p.2.2.1) :=
    hk.differentiableAt (by simp)
  have hs := hd.hasFDerivAt.comp_hasDerivAt _ (speed_deriv p)
  rw [map_smul,smul_eq_mul] at hs
  exact hs

lemma pull (hk : ContDiffAt ℝ ∞ K (toSpeed p)) :
    dir e (K ∘ toSpeed) p = p.2.2.1 * dir j K (toSpeed p) := by
  have hh : DifferentiableAt ℝ (K ∘ toSpeed) (axis p p.2.2.1) :=
    (hk.comp p PhaseWindow.speed_smooth.contDiffAt).differentiableAt (by simp)
  exact (hh.hasFDerivAt.comp_hasDerivAt _ (axis_deriv p _)).unique (pull_d hk)

lemma second (ho : IsOpen U) (hk : Smooth U K) (hp : p ∈ U) :
    dir e (dir e (K ∘ toSpeed)) p =
      dir j K (toSpeed p) + p.2.2.1 * (p.2.2.1 * dir j (dir j K) (toSpeed p)) := by
  have hh : DifferentiableAt ℝ (dir e (K ∘ toSpeed)) (axis p p.2.2.1) :=
    (((hk.compose.contDiffAt (ho.mem_nhds hp)).fderiv_right (m:=∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  apply (hh.hasFDerivAt.comp_hasDerivAt _ (axis_deriv p _)).unique
  have hr := (hasDerivAt_id' p.2.2.1).mul (pull_d (hk.next j p hp))
  rw [one_mul] at hr
  refine hr.congr_of_eventuallyEq ?_
  filter_upwards [(axis_deriv p p.2.2.1).continuousAt.eventually
    (ho.eventually_mem (show axis p p.2.2.1 ∈ U from hp))] with x hx
  exact pull (hk _ hx)

end Tangential.PhaseAction
