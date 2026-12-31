module
public import Proofs.PhaseMass.Cylinder

/-! Embedding periodic families and their derivatives in the common operator core. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMass
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseDecay
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E × ℝ → Line} {p q v : E} {a t s T : ℝ}

def embedD (T : ℝ) (u : Field) : D T := by
  classical
  exact if h : Core T u then ⟨u,h⟩ else 0

lemma embedD_val {u : Field} (h : Core T u) : (embedD T u).val = u := by
  simp only [embedD,dite_eq_left h]

def input (T : ℝ) (f : E × ℝ → Line) (p : E) := embedD T (field f p)
def mass (T : ℝ) (f : E × ℝ → Line) (p : E) := D.embed (input T f p)
def d (v : E) (f : E × ℝ → Line) := step (v,0) f
def y (f : E × ℝ → Line) := step ((0:E),1) f

namespace Bundle

variable [FiniteDimensional ℝ E] (h : Bundle U T f)
include h

omit [FiniteDimensional ℝ E] in
lemma dy_field (hp : p ∈ U) : dy (field f p) = field (y f) p := by
  funext z
  have hh := h.family.param.base.diff (p:=(p,z.2)) ⟨hp,mem_univ _⟩ z.1
  exact (hh.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 p).prodMk (hasDerivAt_id' z.2))).deriv

lemma core (hp : p ∈ U) : Core T (field f p) := by
  refine ⟨h.periodic hp,fun n => ?_⟩
  induction n generalizing f with
  | zero => exact ⟨fun _ => h.smooth hp,h.decay hp⟩
  | succ n ih =>
    refine ⟨ih h,ih h.normal,?_⟩
    simp only [h.dy_field hp]
    exact ih (h.diff (0,1))

lemma val (hp : p ∈ U) : (input T f p).val = field f p := embedD_val (h.core hp)

lemma ae (hp : p ∈ U) :
    (mass T f p : Field) =ᵐ[volume.restrict (region (some T))] field f p := by
  rw [← h.val hp]
  exact D.ae _

omit [FiniteDimensional ℝ E] in
lemma gradient (hp : p ∈ U) (v : E) (z : Pt) :
    field (d v f) p z =
      fderiv ℝ (Function.uncurry f) ((p,z.2),z.1) ((v,0),0) := by
  rw [(PhaseJoint.joint h.family (z:=((p,z.2),z.1)) ⟨hp,mem_univ _⟩).fderiv,
    PhaseJoint.total_apply,zero_mul,add_zero]
  rfl

end Bundle

end Tangential.PhaseMass
