module
public import Proofs.PhaseMetric.Momentum

/-! Lifting polynomial bounds in the physical tube to the full phase parameter space. -/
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

def project : WPoint →L[ℝ] Pt :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Pt)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × Pt))).prod sCoord

def plane (T : ℝ → Field) : ℝ → Profile := fun t => T t ∘ project
def channel (δ : ℝ) : Domain WPoint :=
  ⟨fun t => {x | t*|x.2.2.1| ≤ δ},normal⟩

def PolyBound (D : Domain WPoint) (T : ℝ → Field) :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t,
    |T t (project x)| ≤ C * (1+|D.normal x|)^N

lemma polynomial (D : Domain WPoint) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, (1+|D.normal x|)^N ≤ B * PhaseBound.weight D 0 1 t x := by
  obtain ⟨B,hB,hb⟩ := Wall.Expansion.weight one_pos N
  refine ⟨B,hB,fun x => ?_⟩
  have hh := hb (D.normal x)
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at hh
  simpa only [PhaseBound.weight,pow_zero,mul_one] using hh

lemma from_plane (h : Rates.Higher (PolyBound D) m T) :
    Tier D (Growth D 0) m (plane T) := by
  induction m generalizing T with
  | zero =>
    obtain ⟨C,hC,N,hb⟩ := h.base.2
    obtain ⟨B,hB,hh⟩ := polynomial (t:=1) D N
    refine ⟨Eventually.of_forall fun t x _ => ((h.base.1 t).comp project.contDiff).contDiffAt,
      1,zero_le_one,C*B,by positivity,?_⟩
    filter_upwards [hb] with t ht x hx
    rw [mul_assoc]
    refine (ht x hx).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    simpa only [PhaseBound.weight,pow_zero] using hh x
  | succ m ih =>
    refine ⟨ih h.1,fun v => ?_⟩
    have hx := ((const D (project v).1).moderate m).product (ih h.2.1)
      (R:=Growth D 0) Growth.mul
    have hy := ((const D (project v).2).moderate m).product (ih h.2.2)
      (R:=Growth D 0) Growth.mul
    refine (hx.add hy).congr (Eventually.of_forall fun t x _ =>
      Eventually.of_forall fun y => ?_)
    simp only [plane,Pi.add_apply,Pi.mul_apply,PhaseBound.diff,Function.comp_apply,
      fderiv_comp y (h.diff _ _) (project.differentiable _),project.fderiv,
      ContinuousLinearMap.comp_apply,(Wall.Expansion.actual (h.diff t) _).fderiv,
      differential,add_apply,smul_apply,smul_eq_mul]
    rw [mul_comm (project v).1,mul_comm (project v).2]
    rfl

end Tangential.PhaseTrace
