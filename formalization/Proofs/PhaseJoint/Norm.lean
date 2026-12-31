module
public import Proofs.PhaseJoint.Smooth

/-! A finite basis estimate converting directional control to the multilinear operator norm. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ E)

def cost (i : ι) := ‖LinearMap.toContinuousLinearMap (b.coord i)‖

omit [Fintype ι] in
lemma cost_nonneg (i : ι) : 0 ≤ cost b i := norm_nonneg _

lemma basis_bound (L : E →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, cost b i * ‖L (b i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ =>
    mul_nonneg (cost_nonneg b i) (norm_nonneg _)) fun x => ?_
  conv_lhs => rw [← b.sum_repr x,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_right_comm (cost b i)]
  exact mul_le_mul_of_nonneg_right
    ((LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x) (norm_nonneg _)

lemma increment {F : E → ℝ} {G : ι → E → ℝ} (hf : ContDiffAt ℝ ∞ F p)
    (he : ∀ i, (fun y => fderiv ℝ F y (b i)) =ᶠ[𝓝 p] G i) (m : ℕ) :
    ‖iteratedFDeriv ℝ (m+1) F p‖ ≤ ∑ i, cost b i * ‖iteratedFDeriv ℝ m (G i) p‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun i _ => mul_nonneg (cost_nonneg b i) (norm_nonneg _)) fun w => ?_
  rw [Finset.sum_mul]
  refine (basis_bound b _).trans (Finset.sum_le_sum fun i _ => ?_)
  let ev := ContinuousLinearMap.apply ℝ ℝ (b i)
  have hh : (ev ∘ fderiv ℝ F) =ᶠ[𝓝 p] G i := he i
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) p := hf.fderiv_right (by simp)
  have hval : iteratedFDeriv ℝ m (G i) p =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ F) p) := by
    rw [← (hh.iteratedFDeriv (𝕜:=ℝ) m).eq_of_nhds,ev.iteratedFDeriv_comp_left hd (by simp)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (cost_nonneg b i)
  have hh' := (iteratedFDeriv ℝ m (G i) p).le_opNorm w
  rw [hval] at hh' ⊢
  exact hh'

theorem norm_step {F : E → ℝ} {G : ι → E → ℝ} (hf : ContDiffAt ℝ ∞ F p)
    (he : ∀ i, (fun y => fderiv ℝ F y (b i)) =ᶠ[𝓝 p] G i) {m : ℕ} {D : ι → ℝ}
    (hb : ∀ i, ‖iteratedFDeriv ℝ m (G i) p‖ ≤ D i * B) :
    ‖iteratedFDeriv ℝ (m+1) F p‖ ≤ (∑ i, cost b i * D i) * B := by
  rw [Finset.sum_mul]
  refine (increment b hf he m).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i) (cost_nonneg b i)

end Tangential.PhaseJoint
