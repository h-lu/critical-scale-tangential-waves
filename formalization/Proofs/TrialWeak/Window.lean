module
public import Proofs.TrialWeak.Restriction

/-! The coefficient comparison on the central rectangle with its physical kinetic weights. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect

structure Growth (U : Field) : Prop where
  cont : Continuous U
  bound : ∃ B : ℝ, ∀ x, |U x| ≤ |x.1| + B

variable {v : Jet} {k w d z : ℝ} {U C : Field}

def density (k : ℝ) (U : Field) (v : Jet) : Field := fun p =>
  v.2.1 p ^ 2 + k^2 * v.2.2 p ^ 2 + 2*U p * v.1 p ^ 2

def q (k : ℝ) (U : Field) (v : Jet) := ∫ p in Trials.strip, density k U v p

lemma pot_int (hu : Growth U) (hv : StripTest Trials.strip v) :
    IntegrableOn (fun p => U p * v.1 p^2) Trials.strip :=
  hv.2.int_potential hu.cont hu.bound.choose_spec

lemma int_density (hu : Growth U) (hv : StripTest Trials.strip v) (k : ℝ) :
    IntegrableOn (density k U v) Trials.strip := by
  unfold density
  simp only [mul_assoc]
  exact (hv.2.1.2.1.integrable_sq.add (hv.2.1.2.2.integrable_sq.const_mul _)).add
    ((pot_int hu hv).const_mul _)

lemma scaled_sq (g : Field) (r : ℝ) :
    M (r • scaled g) (r • scaled g) = r^2 * ((9*π)⁻¹ * ∫ p in window, g p ^ 2) := by
  rw [M_smul,M_sym,M_smul,M_scaled,sq,mul_assoc]
  simp only [sq]

lemma window_form (hu : Growth U) (hv : StripTest Trials.strip v) (k : ℝ) :
    energy k (rescale v) + M (((2:ℝ) • scaled U)*(rescale v).1) (rescale v).1 =
      (9*π)⁻¹ * ∫ p in window, density k U v p := by
  have i₁ : IntegrableOn (fun p => v.2.1 p ^ 2) window :=
    (show IntegrableOn (fun p => v.2.1 p ^ 2) Trials.strip volume from hv.2.1.2.1.integrable_sq).mono_set subset_strip
  have i₂ : IntegrableOn (fun p => v.2.2 p ^ 2) window :=
    (show IntegrableOn (fun p => v.2.2 p ^ 2) Trials.strip volume from hv.2.1.2.2.integrable_sq).mono_set subset_strip
  have i₃ := (pot_int hu hv).mono_set subset_strip
  have he : scaled U * scaled v.1 = scaled (U*v.1) := rfl
  simp only [density,mul_assoc (2:ℝ) (U _),energy,rescale]
  erw [integral_add (i₁.add (i₂.const_mul (k^2))) (i₃.const_mul 2),
    integral_add i₁ (i₂.const_mul (k^2)),integral_const_mul,integral_const_mul,
    scaled_sq,scaled_sq,smul_mul_assoc,M_smul,he,M_scaled]
  simp only [Pi.mul_apply,mul_assoc (U _),← sq]
  field_simp
  ring

lemma window_bound {s : Finset ℕ} {r : ℕ → Idx} {a : Vec}
    (hu : Growth U) (hv : StripTest Trials.strip v) (hs : Check s r w z C a)
    (hz : constraint s r a (scaled v.1) = 0) (hk : w^2 ≤ k^2)
    (hm : ∀ x ∈ sqr, C x-z ≤ 2*scaled U x - d) :
    d*sqMass window v.1 ≤ ∫ p in window, density k U v p := by
  have hc : Continuous ((2:ℝ) • scaled U) := (hu.cont.comp σ.continuous).const_smul 2
  have ht := (rescale_form hv).transfer hs hz hc hk hm
  rw [window_form hu hv] at ht
  change d*M (scaled v.1) (scaled v.1) ≤ _ at ht
  rw [M_scaled,mul_left_comm d] at ht
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (9*π)⁻¹)).mp
    (by simpa only [sqMass,sq] using ht)

end Tangential.TrialWeak
