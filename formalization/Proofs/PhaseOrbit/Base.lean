module
public import Proofs.PhaseMass.Smooth
public import Proofs.PhasePath.Scale
public import Proofs.PhaseDecay.Forced

/-! Rotations of the Cartesian phase variables, including at zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

def sweep (p : Point) (t : ℝ) : Point := (p.1,p.2.1,spin t p.2.2)
def vector (p : Point) : Point := (0,0,rot p.2.2)
def theta : Data → Data := vary vector

lemma sweep_zero (p : Point) : sweep p 0 = p := by simp [sweep,spin]

lemma spin_add (α β : ℝ) (Z : Pt) : spin (α+β) Z = spin α (spin β Z) := by
  rw [← represent Z,spin_polar,spin_polar,spin_polar,add_assoc]

lemma sweep_add (p : Point) (α β : ℝ) : sweep p (α+β) = sweep (sweep p β) α := by
  simp only [sweep,spin_add]

lemma sweep_period (p : Point) (t : ℝ) : sweep p (t+tau) = sweep p t := by
  simp only [sweep,spin,tau,sin_add_two_pi,cos_add_two_pi]

lemma sweep_deriv (p : Point) (t : ℝ) : HasDerivAt (sweep p) (vector (sweep p t)) t :=
  (hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2.1).prodMk (rotation_deriv p.2.2 t))

lemma origin (ρ y t : ℝ) : sweep (ρ,y,0) t = (ρ,y,0) := by simp [sweep,spin]

lemma polar_sweep (ρ y I t : ℝ) : sweep (ρ,y,polar I 0) t = (ρ,y,polar I t) := by
  simp only [sweep,spin_polar,add_zero]

lemma vector_smooth (p : Point) : ContDiffAt ℝ ∞ vector p := by unfold vector rot; fun_prop

lemma angular_family (h : Family U u) : Family U (theta u) :=
  fun n => Stage.vary (h n) (fun p _ => vector_smooth p)

lemma theta_zero (u : Data) (ρ y : ℝ) : theta u (ρ,y,0) = 0 := by
  funext s
  simp [theta,vary,step,vector,rot ]
  exact map_zero _

def Stable (U : Set Point) := ∀ p ∈ U, ∀ t, sweep p t ∈ U

lemma stable (g : Geometry) (c : Cells) : Stable (band g c) := by
  intro p hp t
  exact ⟨hp.1,by simpa only [sweep,spin_act] using hp.2⟩

lemma Stable.flow (hs : Stable U) : Flow U vector sweep :=
  ⟨fun p _ => vector_smooth p,hs,fun p _ => sweep_zero p,fun p _ => sweep_deriv p⟩

lemma circle (hs : Stable U) (hu : Family U u) (hp : p ∈ U) (s t : ℝ) :
    HasDerivAt (fun t => u (sweep p t) s) (theta u (sweep p t) s) t :=
  (hu.param.base.diff (hs p hp t) s).hasFDerivAt.comp_hasDerivAt t (sweep_deriv p t)

end Tangential.PhaseOrbit
