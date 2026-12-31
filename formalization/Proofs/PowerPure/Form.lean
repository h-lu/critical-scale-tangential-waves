module
public import Proofs.PowerPure.Residual

/-! Testing the frozen form against the scalar subspace gives precisely the one-dimensional residual. -/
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


open MovingTest PowerSpace

lemma scalar_length (hr : Good R) (hn : ∀ z, proj R R z = 1) (hp : compactLine φ) :
    length mass (PowerForm.pure hr hp) = √(∫ z, φ z^2) := by
  rw [length,mass_pure hr hn,line]
  simp only [sq]

lemma test (e : Focus g c) (hp : compactLine φ) :
    Bound volume φ (length (PowerRank.model e).A (PowerForm.pure (PowerRank.model e).rapid hp)) := by
  have h := (PowerRank.model e).norm (PowerForm.pure (PowerRank.model e).rapid hp)
  rw [scalar_length _ e.axis.2.2.1] at h
  exact (exact_bound (hp.1.continuous.memLp_of_hasCompactSupport hp.2)).weaken h

lemma form (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q) (hp : compactLine φ) (n j : ℕ) :
    (PowerRank.model e).A (Y P e hq n (j+1)) (PowerForm.pure (PowerRank.model e).rapid hp) -
      e.d * mass (Y P e hq n j) (PowerForm.pure (PowerRank.model e).rapid hp) =
      ∫ z in span e.ρ T, residual P e hq n j z * φ z := by
  let b := PowerRank.model e
  have hu := compact_amp hq n j
  have hc := (b.rapid.operator b.moderate).projected b.rapid
  have ha : Continuous (amp e q n j * coeff (Deformation.potential c e.W) e.R -
      deriv (deriv (amp e q n j))) :=
    (hu.1.continuous.mul hc.continuous).sub hu.der.der.1.continuous
  have hi := (line_int ha.locallyIntegrable hp).const_mul (e.ρ^2)
  have hj := (line_int hu.1.continuous.locallyIntegrable hp).const_mul (e.C+1)
  have hk := (line_int (b.rapid.projected (good (Y P e hq n j))).continuous.locallyIntegrable
    hp).const_mul e.d
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [residual_off P hq hz,zero_mul]),Y,Model.A,shifted_apply,energy_pure _ _ e.axis.2.2.1,
    mass_pure _ e.axis.2.2.1,mass_right]
  unfold line
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  erw [← integral_sub (hi.add hj) hk]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,residual,target]
  ring

lemma endpoint (P : Wall.Layer.Patch g) (hB : 0 < B) (hq : Guard e.ρ T M q)
    (h : Limited e B n) (hr : PowerFull.Row P e T D₀ n N) :
    length mass (Y P e hq n N) ≤ (1+B)*D₀ := by
  have hd := Bound.pos (hr.pure 0 (Nat.zero_le _))
  cases N with
  | zero =>
    rw [Y,PowerFull.X,add_mul,one_mul]
    exact (PowerFull.cut_bound hq _ (Bound.restrict (hr.full 0 (Nat.zero_le _))
      (Measure.restrict_mono hr.inc le_rfl))).trans (le_add_of_nonneg_right (by positivity))
  | succ j =>
    rw [Y,scalar_length _ e.axis.2.2.1,add_mul]
    have hy := amp_bound P hq h hB (hr.pure (j+1) (by omega))
    exact (sqrt_le_iff.mpr ⟨hy.pos,hy.diag⟩).trans (le_add_of_nonneg_left (by positivity))

end Tangential.PowerPure
