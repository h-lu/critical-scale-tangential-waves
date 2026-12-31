module
public import Proofs.PhaseFlux.Estimate

/-! Contract the first Cartesian coordinate only, preserving the open band and the closed disk. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAction
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseUpper PhaseBound PhaseAverage PhaseInterior

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t r : ℝ} {q v : KPoint} {p : Point} {U : Set Point} {K : Speed}
  {H : ℝ → Speed} {n m : ℕ}

def contract (r : ℝ) : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.1,p.2.1,r*p.2.2.1,p.2.2.2)
    map_add' := by
      intro p q
      ext <;> simp [mul_add]
    map_smul' := by
      intro a p
      ext <;> simp [mul_left_comm] }

lemma value (r : ℝ) (p : Point) : contract r p = (p.1,p.2.1,r*p.2.2.1,p.2.2.2) := rfl
lemma continuous_contract : Continuous contract := by
  apply continuous_clm_apply.mpr
  intro p
  simp only [value]
  fun_prop

lemma decrease (p : Point) (hr : r ∈ Icc (0:ℝ) 1) :
    action (contract r p).2.2 ≤ action p.2.2 := by
  have hh := mul_le_mul_of_nonneg_right (mul_le_one₀ hr.2 hr.1 hr.2)
    (mul_self_nonneg p.2.2.1)
  simp only [value,action,dot2]
  linarith

lemma stable (hr : r ∈ Icc (0:ℝ) 1) :
    MapsTo (contract r) (zone I) (zone I) :=
  fun p hp => ⟨hp.1,(decrease p hr).trans hp.2⟩

lemma motion (hg : g.Admissible) (c : Cells) :
    Motion (PhaseInterior.patch g c) 1 contract := by
  refine ⟨opened hg c,continuous_contract,fun r hr p hp => ⟨⟨hp.1.1,?_⟩,hp.2⟩⟩
  exact (div_le_div_of_nonneg_right (decrease p hr) (fourThirds_pos hp.1.1).le).trans_lt hp.1.2

def Smooth (U : Set Point) (K : Speed) :=
  ∀ p ∈ U, ContDiffAt ℝ ∞ K (toSpeed p)

lemma Smooth.next (h : Smooth U K) (v : KPoint) : Smooth U (dir v K) :=
  fun p hp => ((h p hp).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

lemma Smooth.compose (h : Smooth U K) : ContDiffOn ℝ ∞ (K ∘ toSpeed) U :=
  fun p hp => ((h p hp).comp p PhaseWindow.speed_smooth.contDiffAt).contDiffWithinAt

end Tangential.PhaseAction
