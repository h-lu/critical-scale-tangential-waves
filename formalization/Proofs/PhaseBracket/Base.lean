module
public import Proofs.PhaseReference.Finish

/-! The Cartesian section bracket and its normal integral. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

def ex : Point := (0,0,1,0)
def ey : Point := (0,0,0,1)
def bracket (u v : Data) : Data := step ex u * step ey v - step ey u * step ex v
def area (u v : Data) := total (bracket u v)

lemma regular (hu : Family U u) (hv : Family U v) : Family U (bracket u v) :=
  ((hu.next ex).mul (hv.next ey)).sub ((hu.next ey).mul (hv.next ex))

lemma value (u v : Data) (p : Point) (s : ℝ) :
    bracket u v p s = step ex u p s * step ey v p s - step ey u p s * step ex v p s := rfl

lemma area_regular (hu : Family U u) (hv : Family U v) :
    ContDiffOn ℝ ∞ (area u v) U := total_smooth (regular hu hv).param

lemma area_d (hu : Family U u) (hv : Family U v) (hp : p ∈ U) (q : Point) :
    fderiv ℝ (area u v) p q = total (step q (bracket u v)) p :=
  total_step (regular hu hv).param hp q

lemma plane (q : Point) (hq : q.1 = 0) (hr : q.2.1 = 0) :
    q = q.2.2.1 • ex + q.2.2.2 • ey := by
  ext <;> simp [hq,hr,ex,ey]

lemma project (u : Data) (q : Point) (hx : q.1 = 0) (hy : q.2.1 = 0)
    (p : Point) (s : ℝ) :
    step q u p s = q.2.2.1 * step ex u p s + q.2.2.2 * step ey u p s := by
  unfold step
  conv_lhs => rw [plane q hx hy]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma polar (u v : Data) (p : Point) (s : ℝ) :
    vary PhaseOrbit.radial u p s * theta v p s - vary PhaseOrbit.radial v p s * theta u p s =
      (2*PhaseScalar.level p)*bracket u v p s := by
  simp only [theta,vary,project _ (PhaseOrbit.radial p) rfl rfl,project _ (vector p) rfl rfl]
  simp only [vector,PhaseOrbit.radial,rot,value,PhaseScalar.level,action,dot2]
  ring

end Tangential.PhaseBracket
