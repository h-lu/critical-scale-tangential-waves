module
public import Proofs.WaveShift.Patch
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Phase derivatives with joint regularity up to a fixed order in a wall chart. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

def box (O : Set Pt) := (univ : Set ℝ) ×ˢ rim O

structure Phase (O : Set Pt) (n : ℕ) (Y : ℝ → Field) : Prop where
  smooth : ∀ p ∈ rim O, ContDiff ℝ ∞ (fun s => Y s p)
  order : ∀ i, ContDiffOn ℝ n (Function.uncurry (phaseJet Y i)) (box O)

lemma phase_zero (Y : ℝ → Field) : phaseJet Y 0 = Y := by
  ext s p
  rw [phaseJet,iteratedDeriv_zero]

lemma phase_next (Y : ℝ → Field) (i : ℕ) : phaseJet Y (i+1) = phaseJet (phaseDeriv Y) i := by
  ext s p
  rw [phaseJet,iteratedDeriv_succ']
  rfl

namespace Phase

lemma base (h : Phase O n Y₀) : ContDiffOn ℝ n (Function.uncurry Y₀) (box O) := by
  simpa only [phase_zero] using h.order 0

lemma next (h : Phase O n Y₀) : Phase O n (phaseDeriv Y₀) :=
  ⟨fun p hp => (contDiff_infty_iff_deriv.mp (h.smooth p hp)).2,fun i => by
    rw [← phase_next]; exact h.order (i+1)⟩

lemma deriv (h : Phase O n Y₀) (hp : p ∈ rim O) (t : ℝ) :
    HasDerivAt (fun s => Y₀ s p) (phaseDeriv Y₀ t p) t :=
  ((h.smooth p hp).differentiable (by simp) t).hasDerivAt

lemma congr (h : Phase O n Y₀) (he : ∀ t, EqOn (Y₁ t) (Y₀ t) (rim O)) :
    Phase O n Y₁ := by
  have hh (p) (hp : p ∈ rim O) : (fun t => Y₁ t p) = (fun t => Y₀ t p) :=
    funext fun t => he t hp
  refine ⟨fun p hp => by rw [hh p hp]; exact h.smooth p hp,fun i => (h.order i).congr ?_⟩
  intro p hp
  exact congrArg (fun f => iteratedDeriv i f p.1) (hh _ hp.2)

lemma add (h : Phase O n Y₀) (k : Phase O n Y₁) :
    Phase O n (fun t => Y₀ t + Y₁ t) := by
  refine ⟨fun p hp => (h.smooth p hp).add (k.smooth p hp),
    fun i => ((h.order i).add (k.order i)).congr ?_⟩
  intro p hp
  exact iteratedDeriv_fun_add ((h.smooth _ hp.2).contDiffAt.of_le (by simp))
    ((k.smooth _ hp.2).contDiffAt.of_le (by simp))

lemma mul (h : Phase O n Y₀) (k : Phase O n Y₁) :
    Phase O n (fun t => Y₀ t * Y₁ t) := by
  refine ⟨fun p hp => (h.smooth p hp).mul (k.smooth p hp),fun i => ?_⟩
  let A (l : ℕ) (p : ℝ × Pt) :=
    (i.choose l:ℝ) * phaseJet Y₀ l p.1 p.2 * phaseJet Y₁ (i-l) p.1 p.2
  have ha (l) : ContDiffOn ℝ n (A l) (box O) :=
    (contDiffOn_const.mul (h.order l)).mul (k.order (i-l))
  refine (ContDiffOn.sum (s:=Finset.range (i+1)) (fun l _ => ha l)).congr ?_
  intro p hp
  exact iteratedDeriv_fun_mul ((h.smooth _ hp.2).contDiffAt.of_le (by simp))
    ((k.smooth _ hp.2).contDiffAt.of_le (by simp))

end Phase

end Tangential.WaveJoint
