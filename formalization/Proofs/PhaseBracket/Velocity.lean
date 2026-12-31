module
public import Proofs.PhaseBracket.Transport

/-! A rotation with invariant angular speed and a constant slow component preserves phase area. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

def speed (t : ℝ) (k : Point → ℝ) (p : Point) := t • slow + k p • vector p

lemma smooth_speed (hk : ContDiffAt ℝ ∞ k p) (t : ℝ) :
    ContDiffAt ℝ ∞ (speed t k) p :=
  contDiffAt_const.add (hk.smul (vector_smooth p))

lemma derivative (hk : DifferentiableAt ℝ k p) (t : ℝ) (q : Point) :
    fderiv ℝ (speed t k) p q = k p • vector q + fderiv ℝ k p q • vector p := by
  have he := (hk.hasFDerivAt.smul PhaseLaw.angularMap.hasFDerivAt).const_add (t • slow)
  exact DFunLike.congr_fun he.fderiv q

lemma angular_zero (hk : PhaseScalar.Basic U k) (hp : p ∈ U) :
    fderiv ℝ k p (vector p) = 0 := by
  have hh := sweep_deriv p 0
  rw [sweep_zero] at hh
  have hd : DifferentiableAt ℝ k (sweep p 0) := by
    rw [sweep_zero]
    exact (hk.smooth _ hp).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt _ hh
  have hc : k ∘ sweep p = fun _ => k p := funext (hk.inv _ hp)
  rw [hc,sweep_zero] at he
  exact he.unique (hasDerivAt_const 0 _)

lemma free (hk : PhaseScalar.Basic U k) (hp : p ∈ U) (t : ℝ) :
    TraceFree (speed t k) p := by
  have hd := (hk.smooth _ hp).differentiableAt (by simp)
  refine ⟨(smooth_speed (hk.smooth _ hp) t).differentiableAt (by simp),?_,?_,?_⟩
  · intro q
    simp [derivative hd,vector]
  · intro q
    simp [derivative hd,vector]
  have hh := angular_zero hk hp
  rw [plane (vector p) rfl rfl,map_add,map_smul,map_smul] at hh
  simp only [derivative hd,vector,rot,ex,ey,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at hh ⊢
  linarith

end Tangential.PhaseBracket
