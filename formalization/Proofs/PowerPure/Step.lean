module
public import Proofs.PowerPure.Form

/-! Variational comparison for every scalar inverse step. -/
@[expose] public noncomputable section
namespace Tangential.PowerPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice PowerAxis TubeMeasure Deformation PowerForm
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}

variable {D₀ : ℝ} {φ ψ : Line} {N : ℕ}


open PowerSpace

lemma step (P : Wall.Layer.Patch g) (hT : 0 < T) (hM : 0 < M)
    (hB : 0 < B) (hC : 0 < C) (hq : Guard e.ρ T M q)
    (h : Accuracy e T B C n) (hr : PowerFull.Row P e T D₀ n N) (hj : j < N) :
    Step mass (PowerRank.model e).A e.d (Y P e hq n (j+1)) (Y P e hq n j)
      (PowerForm.scalar e.R) (2*cost e.ρ M B C e.d*D₀/T) := by
  rintro v ⟨φ,hp,hv⟩
  have he : v = PowerForm.pure (PowerRank.model e).rapid hp := Subtype.ext hv
  rw [he,form P hq hp]
  have hf := (fiber_bound (hr.pure (j+1) (by omega))).add
    (fiber_bound (hr.pure j (by omega)))
  have ht := (test e hp).restrict (Measure.restrict_le_self (s:=span e.ρ T) (μ:=volume))
  refine (hf.against ht (div_nonneg (cost_pos (ρ:=e.ρ) hM hB hC (gap_pos e)).le hT.le) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (span e.ρ T) from measurableSet_Icc)]
      with z hz
    rw [abs_mul,Pi.add_apply,abs_of_nonneg (add_nonneg (fiber_pos ..) (fiber_pos ..))]
    exact mul_le_mul_of_nonneg_right (point P hT hM hB hC hq hr.inc h hz j) (abs_nonneg _)
  ring

end Tangential.PowerPure
