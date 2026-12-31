module
public import Proofs.AxisLimit.Profile

/-! The moving peak and elliptic estimates with constants independent of the cell and centre. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

variable {c : Cells}

/-- Uniform version of the peak argument of Deformation.peak. -/
theorem uniform_peak (hc : c.Lines) :
    ∃ D > 0, ∀ W, PositiveCell c.upper W → EvenZ W → ∀ x : ℝ, ∀ p : Pt,
      shift W x p ≤ (D*P c W x)*exp (c.μ*|p.2|) := by
  obtain ⟨D,hD,hh⟩ := Tail.peak_charge hc
  refine ⟨D,hD,fun W hw heven x => ?_⟩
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

def normalized (c : Cells) (W : Field) (z : ℝ) := (P c W z)⁻¹ • shift W z

lemma uniform_higher {W : ℕ → Field} {z : ℕ → ℝ}
    (hc : c.Lines) (hw : ∀ i, PositiveCell c.upper (W i)) (he : ∀ i, EvenZ (W i))
    (n : ℕ) : Higher (Tilted c.μ) n (fun i => normalized c (W i) (z i)) := by
  obtain ⟨D,hD,hd⟩ := uniform_peak hc
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨d,hh⟩ := hc.isUpper.confines.lower
  let Y (i) := shift (W i) (z i)
  have hy (i) : PositiveCell c.upper (Y i) := (hw i).shift _
  let Z : ℕ → Field := (fun _ _ => (2:ℝ)) * (fun _ => liftLine c.upper) - Y
  refine Tail.higher (V:=Z) (d:=d+B) hc.mu_pos.le hD
    (fun i => ((hy i).smooth hc.isUpper).const_smul (P c (W i) (z i))⁻¹) ?_ ?_ ?_ ?_ n
  · intro i x
    have hp : 0 < P c (W i) (z i) := Tail.proj_pos hc (hw i) (z i)
    rw [smul_eq_mul,abs_of_pos (mul_pos (inv_pos.mpr hp) ((hy i).2.2 _)),inv_mul_le_iff₀ hp]
    exact (hd _ (hw i) (he i) (z i) x).trans_eq (by ring)
  · intro i
    change lap ((P c (W i) (z i))⁻¹ • Y i) = Z i * ((P c (W i) (z i))⁻¹ • Y i)
    rw [lap_smul]
    ext x
    simp only [Z,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine]
    linear_combination -(P c (W i) (z i))⁻¹ * (hy i).1.2 x
  · intro i x
    simp only [Z,Pi.sub_apply,Pi.mul_apply,liftLine]
    linarith only [hh x.1,((hy i).bound x).trans (hb _ (hy i))]
  intro m
  have he' := deficits hc.isUpper hB hy (fun i x _ => ((hy i).2.1.le_sup x).trans
    (hb _ (hy i))) (fun i => (hy i).smooth hc.isUpper) m
  exact Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul
    (higher_const ℕ 2 m) (upper ℕ hc.isUpper m)) (Higher.map (fun _ h => h.growth) he')

end Tangential.TailAxis

