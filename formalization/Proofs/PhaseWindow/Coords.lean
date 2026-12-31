module
public import Proofs.PhaseBound.Flat

/-! The phase domains and reduction of invariant spatial estimates to compact parameter sets. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

def window (I : ℝ) : Domain WPoint := ⟨fun _ => wRange I,normal⟩
def actions (I : ℝ) : Domain KPoint := ⟨fun _ => kRange I,0⟩
def disk (I : ℝ) : Domain Point := ⟨fun _ => zone I,0⟩

def param : WPoint →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ Point ℝ).comp split.toContinuousLinearEquiv.toContinuousLinearMap
def label : WPoint → KPoint := toSpeed ∘ param

lemma param_mem (hx : x ∈ wRange I) : param x ∈ zone I := hx
lemma label_mem (hx : x ∈ wRange I) : label x ∈ kRange I := in_range (param_mem hx)

lemma bounded_point (hg : g.Admissible) (hk : ∀ p ∈ zone I, ContDiffAt ℝ ∞ k p)
    (hp : ∀ p, k (translated g p) = k p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ zone I, ‖iteratedFDeriv ℝ m k p‖ ≤ C := by
  obtain ⟨B,hb⟩ := (compact_piece g I).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ m k) (fun p hq =>
      ((hk p (piece_zone hq)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  have hper : Function.Periodic k (0,g.ell,0) := by
    rintro ⟨ρ,y,Z⟩
    simpa only [translated,Prod.mk_add_mk,add_zero] using hp (ρ,y,Z)
  refine ⟨|B|+1,by positivity,?_⟩
  rintro ⟨ρ,y,Z⟩ hz
  have hh : Function.Periodic (fun y => iteratedFDeriv ℝ m k (ρ,y,Z)) g.ell := by
    intro y
    simpa only [Prod.mk_add_mk,add_zero] using periodic_deriv hper m (ρ,y,Z)
  obtain ⟨r,hr,he⟩ := PhasePath.reduce hh hg y
  rw [← he]
  exact (hb (ρ,r,Z) ⟨hz.1,hr,hz.2⟩).trans ((le_abs_self _).trans (lt_add_one _).le)

lemma periodic (hg : g.Admissible) (hk : ∀ p ∈ zone I, ContDiffAt ℝ ∞ k p)
    (hp : ∀ p, k (translated g p) = k p) :
    Bounded (window I) 0 (fun _ => k ∘ param) := by
  apply bounded_of (Eventually.of_forall fun _ x hx =>
    (hk _ (param_mem hx)).comp x param.contDiff.contDiffAt)
  intro m
  obtain ⟨C,hC,hb⟩ := bounded_point hg hk hp m
  refine ⟨C*(‖param‖^m+1),by positivity,Eventually.of_forall fun t x hx => ?_⟩
  rw [pow_zero,mul_one]
  exact (restrict_le param (hk _ (param_mem hx)) _).trans
    (mul_le_mul (hb _ (param_mem hx)) (lt_add_one _).le (by positivity) hC.le)

lemma frequency (hg : g.Admissible) {k : Point → ℝ} (hk : ∀ p ∈ zone I, ContDiffAt ℝ ∞ k p)
    (hp : ∀ p, k (translated g p) = k p) : Bounded (disk I) 0 (fun _ => k) := by
  apply bounded_of (Eventually.of_forall fun _ => hk)
  intro m
  obtain ⟨C,hC,hb⟩ := bounded_point hg hk hp m
  exact ⟨C,hC,Eventually.of_forall fun _ p hq => (hb _ hq).trans_eq (by simp)⟩

end Tangential.PhaseWindow
