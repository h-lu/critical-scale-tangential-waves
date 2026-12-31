module
public import Proofs.PhaseOrbit.Parts
public import Proofs.PhaseEven.Extension

/-! Descent of smooth invariant functions to the action, also at zero. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScalar
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

variable {f d : Point → ℝ} {x : Pt} {j : ℝ}

def base (p : Point) : Pt := (p.1,p.2.1)
def place (x Z : Pt) : Point := (x.1,x.2,Z)
def line (z : ℝ × Pt) := place z.2 (z.1,0)
def level (p : Point) := action p.2.2
def axisSet (U : Set Point) := {x : Pt | place x 0 ∈ U}
def coordinates (p : Point) : ℝ × Pt := (level p,base p)
def ray (f : Point → ℝ) := f ∘ line

structure Basic (U : Set Point) (f : Point → ℝ) : Prop where
  smooth : ∀ p ∈ U, ContDiffAt ℝ ∞ f p
  inv : ∀ p ∈ U, ∀ α, f (sweep p α) = f p

lemma level_smooth (p : Point) : ContDiffAt ℝ ∞ level p :=
  (act_analytic _).contDiffAt.comp p (f:=fun q : Point => q.2.2) (by fun_prop)

lemma level_sweep (p : Point) (α : ℝ) : level (sweep p α) = level p := spin_act _ _
lemma level_nonneg (p : Point) : 0 ≤ level p := act _
lemma level_zero : level p = 0 ↔ p.2.2 = 0 := PhaseDisk.origin
lemma coordinates_smooth (p : Point) : ContDiffAt ℝ ∞ coordinates p :=
  (level_smooth p).prodMk (by unfold base; fun_prop)
lemma line_smooth : ContDiff ℝ ∞ line := by unfold line place; fun_prop

lemma axis_open (ho : IsOpen U) : IsOpen (axisSet U) :=
  ho.preimage (show Continuous (fun x => place x 0) by unfold place; fun_prop)

lemma line_flip (z : ℝ × Pt) : line (PhaseEven.flip z) = sweep (line z) π := by
  simp [PhaseEven.flip,line,place,sweep,spin]

lemma line_polar (x : Pt) (j : ℝ) : line (√(2*j),x) = place x (polar j 0) := by
  simp [line,place,polar]

lemma polar_section (p : Point) :
    place (base p) (polar (level p) 0) = sweep p (-angle p.2.2) := by
  have he : spin (-angle p.2.2) p.2.2 = polar (action p.2.2) 0 := by
    conv_lhs => arg 2; rw [← represent p.2.2]
    rw [spin_polar,neg_add_cancel]
  rw [sweep,he]; rfl

variable (ho : IsOpen U) (hf : Basic U f)
include ho hf

lemma Basic.even (hx : x ∈ axisSet U) : PhaseEven.EvenAt (ray f) x := by
  have hh : line (0,x) ∈ U := hx
  refine ⟨(hf.smooth _ hh).comp _ line_smooth.contDiffAt,?_⟩
  filter_upwards [line_smooth.continuous.continuousAt.eventually (ho.mem_nhds hh)] with z hz
  rw [ray,Function.comp_apply,line_flip,hf.inv _ hz]
  rfl

lemma Basic.descent : ∃ g, PhaseEven.Descent (axisSet U) (ray f) g :=
  PhaseEven.descent (axis_open ho) (fun _ hx => hf.even ho hx)

omit ho in
lemma Basic.value {G : ℝ × Pt → ℝ} (he : PhaseEven.Descent (axisSet U) (ray f) G)
    (hp : p ∈ U) : G (coordinates p) = f p := by
  rw [coordinates,he.value _ (level_nonneg p),ray,Function.comp_apply,line_polar,
    polar_section,hf.inv _ hp]

end Tangential.PhaseScalar
