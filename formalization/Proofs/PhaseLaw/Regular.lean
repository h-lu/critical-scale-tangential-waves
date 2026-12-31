module
public import Proofs.PhaseScale.Close

/-! Algebra and differentiation on the periodic profile class. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

namespace Regular

lemma add (hu : Regular g c u) (hv : Regular g c v) : Regular g c (u+v) :=
  ⟨hu.family.add hv.family,fun p => by simp only [Pi.add_apply,hu.periodic,hv.periodic]⟩

lemma sub (hu : Regular g c u) (hv : Regular g c v) : Regular g c (u-v) :=
  ⟨hu.family.sub hv.family,fun p => by simp only [Pi.sub_apply,hu.periodic,hv.periodic]⟩

lemma neg (hu : Regular g c u) : Regular g c (-u) :=
  ⟨hu.family.neg,fun p => by simp only [Pi.neg_apply,hu.periodic]⟩

lemma mul (hu : Regular g c u) (hv : Regular g c v) : Regular g c (u*v) :=
  ⟨hu.family.mul hv.family,fun p => by simp only [Pi.mul_apply,hu.periodic,hv.periodic]⟩

lemma smul (hu : Regular g c u) (t : ℝ) : Regular g c (t • u) :=
  ⟨hu.family.const_mul t,fun p => by simp only [Pi.smul_apply,hu.periodic]⟩

lemma scale (hu : Regular g c u) (hk : Freq g c k) : Regular g c (scalar k*u) :=
  ⟨hu.family.scale hk.smooth,fun p => by
    funext s; simp only [Pi.mul_apply,scalar,hk.periodic,hu.periodic]⟩

lemma zero (hg : g.Admissible) (c : Cells) : Regular g c 0 :=
  ⟨Family.zero (open_band hg c),fun _ => rfl⟩

lemma normal (hu : Regular g c u) : Regular g c (dn u) :=
  ⟨hu.family.d,fun p => congrArg deriv (hu.periodic p)⟩

lemma step_period (hu : Regular g c u) (q p : Point) :
    step q u (translated g p) = step q u p := by
  let z : Point := (0,g.ell,0)
  have h (p : Point) : p + z = translated g p := by
    rcases p with ⟨ρ,y,Z⟩
    simp [z,translated]
  funext s
  have he : (fun x => u (x+z) s) = fun x => u x s :=
    funext fun x => by rw [h x,hu.periodic]
  rw [step,step,← h p,← fderiv_comp_add_right,he]

lemma next (hu : Regular g c u) (q : Point) : Regular g c (step q u) :=
  ⟨hu.family.next q,hu.step_period q⟩

lemma angular (hu : Regular g c u) : Regular g c (theta u) :=
  ⟨angular_family hu.family,fun p => hu.step_period (vector p) p⟩

end Regular
end Tangential.PhasePath
