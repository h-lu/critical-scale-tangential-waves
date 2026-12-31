module
public import Proofs.PhaseUpper.Trace

/-! The physical geometry supplies the polynomial data for the all-orders induction. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

def bend (g : Geometry) := fun p : Point => p.1*g.curvature p.2.1
def metric (g : Geometry) (t : ℝ) : Data :=
  1 + t • (scalar (bend g) * stretchLine id)

def state (g : Geometry) (c : Cells) (f : ℕ → Field) : ℕ → Data
  | 0 => PhaseScale.upper g c
  | i+1 => scalar Prod.fst * lift (f (i+1))

lemma bend_freq (hg : g.Admissible) (c : Cells) : Freq g c (bend g) := by
  refine ⟨⟨fun p _ => ?_,fun _ _ _ => rfl⟩,fun p => ?_⟩
  · have hd := (SectionCut.curvature_reg hg).smooth
    unfold bend
    fun_prop
  · rw [bend,translated,hg.frame.curvature_period]; rfl

lemma rho_freq (g : Geometry) (c : Cells) : Freq g c Prod.fst :=
  ⟨⟨fun _ _ => contDiffAt_fst,fun _ _ _ => rfl⟩,fun _ => rfl⟩

lemma inputs (hg : g.Admissible) (hc : c.Lines) (hu : ∀ i, Source g (f i)) :
    Inputs g c (metric g) (state g c f) := by
  have hm := (Coeff.scalar (bend_freq hg c)).mul (Coeff.position g c)
  refine ⟨.add (.const (.one g c)) (.shift (.const hm)),by simp [metric],?_,?_,rfl,?_⟩
  · intro t p _ hp
    funext s
    simp [metric,scalar,bend,hp]
  · rintro (_|i)
    · exact Coeff.upper hg hc
    exact (Coeff.scalar (rho_freq g c)).mul ((hu _).coeff hg c)
  intro i p _ hp
  funext s
  simp [state,scalar,hp]

variable {T : ℝ → Field} {δ : ℝ} (b : Frame c c.LStar)

theorem Trace.expand (h : ActionData c F P) (hg : g.Admissible) (ht : Trace g c A T δ) :
    ∃ k u v, Expansion b g (metric g) (state g c (Wall.Expansion.term T)) k u v :=
  expansion b h hg (inputs hg h.lines ht.source)

end Tangential.PhaseUpper
