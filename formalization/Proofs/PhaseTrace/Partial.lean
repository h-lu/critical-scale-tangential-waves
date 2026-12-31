module
public import Proofs.PhaseTrace.Leading

/-! The affine deformation of the upper series and the exact split after the leading coefficient. -/
@[expose] public noncomputable section
namespace Tangential.PhaseTrace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow PhaseMetric
open Wall.Expansion hiding Growth Data

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

variable {T S : ℝ → Field} {f : Field} {δ : ℝ}

def lump (T : ℝ → Field) (i : ℕ) : ℝ → Profile :=
  fun t => t^i • (term T i ∘ project)
def change (T : ℝ → Field) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), lump T i) - plane (fun _ => term T 0)
def rho : ℝ → Profile := fun _ x => x.1

lemma change_zero (T : ℝ → Field) : change T 0 = 0 := by
  funext t x
  simp [change,lump,plane]

lemma change_succ (T : ℝ → Field) (n : ℕ) :
    change T (n+1) = change T n + lump T (n+1) := by
  rw [change,change,Finset.sum_range_succ]
  abel

lemma polynomial_state (g : Geometry) (c : Cells) (T : ℝ → Field) (n : ℕ) :
    fields (PhaseStep.trunc (state g c (term T)) n) =
      (fun _ => top g c) + rho * change T n := by
  induction n with
  | zero => rw [PhaseStep.trunc_zero,change_zero,mul_zero,add_zero]; rfl
  | succ n ih =>
    rw [PhaseStep.trunc_next,change_succ,mul_add,← add_assoc,← ih]
    funext t x
    change write (PhaseStep.trunc (state g c (term T)) n t) x +
      t^(n+1) * (x.1 * term T (n+1) (project x)) =
      write (PhaseStep.trunc (state g c (term T)) n t) x +
        x.1 * (t^(n+1) * term T (n+1) (project x))
    ring

lemma rho_bound (hg : g.Admissible) (I : ℝ) :
    Bounded (PhaseMetric.strip I) 0 rho :=
  periodic hg (k:=Prod.fst) (fun _ _ => contDiffAt_fst) (fun _ => rfl)

lemma change_bound (h : All δ T) (hd : 0 < δ) (I : ℝ) (n : ℕ) :
    Moderate (PhaseMetric.strip I) 0 (change T n) := by
  refine Jets.sub (Jets.sum ?_) (coefficient h hd I 0)
  intro i _
  exact ((powers (PhaseMetric.strip I) i).moderate.mul
    (coefficient h hd I i)).lower (Nat.zero_le _)

lemma exact_split (T : ℝ → Field) (n : ℕ) (ht : 0 < t) (x : WPoint) :
    T t (project x) - term T 0 (project x) - change T n t x =
      t^(n+1) * rest T (n+1) t (project x) := by
  have he := congrFun (remainder_identity ht T (n+1)) (project x)
  simp only [change,plane,lump,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Function.comp_apply] at he ⊢
  rw [← he]
  ring

end Tangential.PhaseTrace
