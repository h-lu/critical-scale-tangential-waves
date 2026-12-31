module
public import Proofs.CylTest.Slices

/-! Convergence of local tests on the cover, using a fixed integrable majorant in each direction. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}


variable {Y τ : ℕ → ℝ} {H G : ℕ → Field}

lemma cut_zero (hc : ∀ j, Continuous (H j)) (hb : ∀ j, Bound C (H j))
    (ht : ∀ x : Pt, Tendsto (fun j => H j (x.1,x.2+Y j)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => cut (H j) (t+Y j)) atTop (𝓝 0) := by
  have hm (j : ℕ) : AEStronglyMeasurable (fun s => H j (s,t+Y j)) volume :=
    ((hc j).comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
  have hu := tendsto_integral_of_dominated_convergence (f:=fun _ : ℝ => (0:ℝ))
    (fun s => C*envelope s) hm (env_int.const_mul C) (fun j => Eventually.of_forall fun s =>
      (Real.norm_eq_abs _).trans_le (hb j (s,t+Y j)))
    (Eventually.of_forall fun s => ht (s,t))
  simpa only [cut,integral_zero] using hu

lemma test_zero (hs : ∀ j, 0 < τ j) (hc : ∀ j, Smooth (τ j) (H j))
    (hb : ∀ j, Bound C (H j))
    (ht : ∀ x : Pt, Tendsto (fun j => H j (x.1,x.2+Y j)) atTop (𝓝 0))
    (hφ : compactLine φ) :
    Tendsto (fun j => ∫ x in region (some (τ j)), (transverse (roll (τ j) (Y j) φ)*H j) x)
      atTop (𝓝 0) := by
  let A := C * ∫ s, envelope s
  have hm (j : ℕ) : AEStronglyMeasurable (fun t => φ t*cut (H j) (t+Y j)) volume :=
    (hφ.1.continuous.mul ((cut_cont (hc j).reg.continuous (hb j)).comp
      (continuous_id'.add continuous_const))).aestronglyMeasurable
  have hd (j : ℕ) : ∀ᵐ t, ‖φ t*cut (H j) (t+Y j)‖ ≤ |φ t| * A := by
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (cut_bound (hb j) _) (abs_nonneg _)
  have he (t : ℝ) : Tendsto (fun j => φ t*cut (H j) (t+Y j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cut_zero (fun j => (hc j).reg.continuous) hb ht t).const_mul (φ t)
  have hu := tendsto_integral_of_dominated_convergence (f:=fun _ : ℝ => (0:ℝ))
    (fun t => |φ t| * A) hm
    ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2).abs.mul_const A) hd
    (Eventually.of_forall he)
  rw [integral_zero] at hu
  exact hu.congr fun j => (lift (hs j) (hc j) (hb j) hφ _).symm

lemma product_zero (hs : ∀ j, 0 < τ j) (hc : ∀ j, Smooth (τ j) (H j))
    (hb : ∀ j, Bound C (H j)) (hg : ∀ j, Smooth (τ j) (G j))
    (hd : ∀ j x, |G j x| ≤ D)
    (ht : ∀ x : Pt, Tendsto (fun j => G j (x.1,x.2+Y j)) atTop (𝓝 0))
    (hφ : compactLine φ) :
    Tendsto (fun j => pair (some (τ j)) (transverse (roll (τ j) (Y j) φ)*H j) (G j))
      atTop (𝓝 0) := by
  have hh (x : Pt) : Tendsto (fun j => (H j*G j) (x.1,x.2+Y j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun j => C*|G j (x.1,x.2+Y j)|) (fun j => ?_) ?_
    · rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_right ((hb j).sup _) (abs_nonneg _)
    · simpa using (ht x).abs.const_mul C
  simpa only [pair,Pi.mul_apply,mul_assoc] using test_zero hs (fun j => (hc j).mul (hg j))
    (fun j => (hb j).right (hd j)) hh hφ

end Tangential.CylTest
