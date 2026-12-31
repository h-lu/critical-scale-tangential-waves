module
public import Proofs.Direction.Projection

/-! Moving the peak-charge estimate from a trough to an arbitrary centre. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {c : Cells} {W : Field}

/-- The weighted supremum argument of Tail.wave_bound now uses the
two-sided projection estimate at the moving section. -/
theorem peak (hc : c.Lines) (hw : PositiveCell c.upper W) (heven : EvenZ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, ∀ p : Pt,
      shift W x p ≤ (D*P c W x)*exp (c.μ*|p.2|) := by
  obtain ⟨D,hD,hh⟩ := Tail.peak_charge hc
  refine ⟨D,hD,fun x => ?_⟩
  let g (z : ℝ) := exp (-c.μ*|z|)*W (0,z+x)
  have hg : BddAbove (range g) := by
    refine ⟨supAbs univ W,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (mul_le_of_le_one_left (hw.2.2 _).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.mu_pos.le) (abs_nonneg _)))
      ).trans (hw.bound _)
  let A := ⨆ z, g z
  have hA : 0 < A := (mul_pos (exp_pos _) (hw.2.2 _)).trans_le (le_ciSup hg 0)
  have hm (s z : ℝ) : W (s,z+x) ≤ A*exp (c.μ*|z|) := by
    have hl : g z ≤ A := le_ciSup hg z
    unfold g at hl
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at hl
    exact (hw.le_axis hc.isUpper s _).trans hl
  obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup (half_lt_self hA)
  let M := A*exp (c.μ*|z|)
  have h0 : M/2 ≤ shift W (z+x) (0,0) := by
    unfold g at hz
    rw [neg_mul,exp_neg,lt_inv_mul_iff₀ (exp_pos _)] at hz
    simp only [shift,zero_add,M]
    linarith
  have hl := hh (hw.shift (z+x)) (by unfold M; positivity) h0 (fun p => by
    simp only [shift,← add_assoc,M,mul_assoc,← exp_add]
    refine (hm p.1 (p.2+z)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
    rw [← mul_add,add_comm |z|]
    exact mul_le_mul_of_nonneg_left (abs_add_le ..) hc.mu_pos.le)
  have he : Tail.proj c.φplus W (z+x) ≤ exp (c.μ*|z|)*Tail.proj c.φplus W (x) := by
    exact projection_growth hc hw heven x z
  simp only [Tail.proj,shift,zero_add,M] at hl
  have ha : A ≤ D*Tail.proj c.φplus W (x) := by
    apply le_of_mul_le_mul_right _ (exp_pos (c.μ*|z|))
    exact hl.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))
  exact fun p => (hm p.1 p.2).trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le)


end Tangential.Deformation

