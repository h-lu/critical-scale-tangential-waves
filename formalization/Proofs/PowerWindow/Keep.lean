module
public import Proofs.PowerWindow.Cut

/-! A positive fraction of the initial mass remains on every sufficiently large square. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}


lemma retain (P : Wall.Layer.Patch g) (hu : g.Solution h u) (hρ : 0 < ρ) (ht : 0 < t)
    (hw : Confining g h u k t) (hT : 4 ≤ T) (hq : Guard ρ T M q)
    (hf : ContDiffOn ℝ ∞ f g.closed) (hn : amount g h y Z 1 (fun x => f x ^ 2) = 1)
    (he : amount g h y Z 1 (PowerSelect.energy g h u k f) ≤ B) (hB : 8*B ≤ t*T) :
    ρ/2 ≤ PowerSpace.length PowerForm.mass (cut hq (smooth_wave P hf ρ h y Z)) := by
  have b : Tube g h := ⟨P.geo,hu.1⟩
  let v := cut hq (smooth_wave P hf ρ h y Z)
  have hi := (PowerForm.l2 v).integrable_sq
  have ha := measured_int b hρ (energy_cont (k:=k) P.geo hu hf) y Z 1
  have hb := (region_mem b hρ 1 (smooth_wave P hf ρ h y Z).continuous).integrable_sq
  have hq' := integral_mono_ae hb ((hi.restrict (s:=region g ρ h 1)).add
    (ha.integrable.const_mul (4/(t*T)))) (by
      filter_upwards [ae_restrict_mem region_meas] with p hp
      exact keep P hu.1 hρ ht hw hT hq hf hp y Z)
  simp only [Pi.add_apply] at hq'
  rw [wave_mass P hu.1 hρ hf,hn,mul_one,integral_add (hi.restrict)
    (ha.integrable.const_mul _),integral_const_mul,total b hρ (energy_cont P.geo hu hf)] at hq'
  have h₁ := setIntegral_le_integral (s:=region g ρ h 1) hi
    (Eventually.of_forall fun p => sq_nonneg _)
  have h₂ : 4/(t*T)*amount g h y Z 1 (PowerSelect.energy g h u k f) ≤ 1/2 := by
    have hT' : 0 < T := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < t*T)]
    linarith
  change ρ/2 ≤ PowerSpace.length PowerForm.mass v
  rw [PowerSpace.length,PowerForm.mass_diag,sqMass,Measure.restrict_univ]
  apply Real.le_sqrt_of_sq_le
  linarith only [hq',h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg ρ),sq_nonneg ρ]

end Tangential.PowerWindow
