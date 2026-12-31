module
public import Proofs.PhaseSection.Metric

/-! The two exact identities behind the section transport equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

def insert (q : Point) : WPoint := (q.1,q.2.1,0,q.2.2)

lemma step_write (hu : Family U u) (hp : p ∈ U) (q : Point) (s : ℝ) :
    step q u p s = fderiv ℝ (write u) (p.1,p.2.1,s,p.2.2) (insert q) := by
  have hd := (PhaseJoint.smoothAt hu hp s).differentiableAt (by simp)
  rw [write,fderiv_comp (p.1,p.2.1,s,p.2.2) (f:=PhasePath.split) hd (PhasePath.split.differentiable _),PhasePath.split.fderiv,
    ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ (Function.uncurry u) (p,s) (q,0)
  rw [PhaseJoint.direction hu (z:=(p,s)) hp]
  simp only [PhaseJoint.dir,zero_smul,add_zero]
  rfl

variable (d : Built g c A I)

def accel (t : ℝ) := vary (direction d t) (mom d t) + dn (normal d t)
def load (t : ℝ) := metric d t * PhaseLaw.potential (state d t) (pos d t)

lemma accel_family (ht : d.Valid t) : Family (interior g c) (accel d t) :=
  ((momentum d ht).field (regular_speed d ht)).add (normal_family d ht).d

lemma drift_eq (hu : Family U u) (hp : p ∈ U) (s t : ℝ) :
    vary (direction d t) u p s = drift t (d.K t) (write u) (p.1,p.2.1,s,p.2.2) := by
  have he : insert (direction d t p) = (0,t,0,d.K t (toSpeed p) • rot p.2.2) := by
    simp [insert,direction,PhaseBracket.speed,freq,slow,vector]
  rw [vary,step_write hu hp,he]
  rfl

lemma velocity (ht : d.Valid t) :
    EqOn (vary (direction d t) (pos d t)) (metric d t * mom d t) (interior g c) := by
  intro p hp
  funext s
  have hh := ht.2.2.2 (p.1,p.2.1,s,p.2.2) (le_of_lt hp.2)
  have hn : d.approx.metric g t (p.1,p.2.1,s,p.2.2) ≠ 0 := by linarith
  rw [drift_eq d (u:=pos d t) (profile d ht) hp]
  exact (mul_div_cancel₀ _ hn).symm

lemma force_eq (ht : d.Valid t) (hp : p ∈ interior g c) (s : ℝ) :
    PhaseDefect.physical d t (p.1,p.2.1,s,p.2.2) =
      load d t p s - accel d t p s := by
  rw [accel,Pi.add_apply,Pi.add_apply,drift_eq d (u:=mom d t) (momentum d ht) hp]
  change load d t p s - dn (normal d t) p s -
      drift t (d.K t) (write (mom d t)) (p.1,p.2.1,s,p.2.2) = _
  abel

lemma area_derivative (ht : d.Valid t) (hp : p ∈ interior g c) :
    fderiv ℝ (form d t) p (direction d t p) =
      total (bracket (pos d t) (accel d t)) p :=
  derivative_area (profile d ht) (momentum d ht) (normal_family d ht) (regular_speed d ht)
    hp (free (invariant d ht) hp t)
    (parallel ((profile d ht).field (regular_speed d ht)) (momentum d ht)
      (fixed_metric d t) (velocity d ht)) (normal_parallel d ht)

end Tangential.PhaseSection
