module
public import Proofs.CapTrack.Lipschitz

/-! Comparing an approximate orbit with the exact rotation through any time, with at most quadratic loss. -/
@[expose] public noncomputable section
namespace Tangential.CapTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk PhaseGraph CylPath CapOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def backwards (d : Built g c A I₀) (h I δ : ℝ) (Z : ℝ → Pt) (t : ℝ) :=
  spin (-(phase d h 1 I δ t)) (Z t)

lemma separation (α : ℝ) (X Y : Pt) :
    ‖X-Y‖ ≤ 2*‖spin (-α) X - spin (-α) Y‖ := by
  have he := spin_bound α (spin (-α) (X-Y))
  rw [← spin_add,add_neg_cancel,show spin 0 (X-Y) = X-Y by simp [spin]; rfl,spin_sub] at he
  exact he

def loss (I L T : ℝ) := 4*(1+L*(2*bound I*T)*bound I)*T

lemma loss_nonneg (hL : 0 ≤ L) (hT : 0 ≤ T) (I : ℝ) : 0 ≤ loss I L T := by
  unfold loss bound
  positivity

lemma backwards_d (w : Path d h 1 I) (hz : Differentiable ℝ z₀) (δ t : ℝ) :
    HasDerivAt (backwards d h I δ z₀) (spin (-(phase d h 1 I δ t))
      (deriv z₀ t - d.approx.freq h (h*t) I • rot (z₀ t))) t :=
  spin_d (hz t).hasDerivAt (w.derivative δ t)

lemma backwards_est (w : Path d h 1 I) (hz : Differentiable ℝ z₀)
    (ht : ∀ t, action (z₀ t) ≤ I₀) (he : ∀ t, mag (CapDrift.deviation d h z₀ t) ≤ e)
    (hL : 0 < L) (hl : RateBound d h L) (ha : action (z₀ y) = I)
    (δ : ℝ) (hty : |t-y| ≤ T) :
    ‖deriv (backwards d h I δ z₀) t‖ ≤ 2*(e + L*(2*bound I₀*e*T)*bound I₀) := by
  have h₀ := (Arc.mag_nonnegative _).trans (he t)
  have hr : 0 ≤ bound I₀ := sqrt_nonneg _
  have hT := (abs_nonneg _).trans hty
  have hk := act_lip d h hz ht he t y
  rw [ha] at hk
  have hf := hl (h*t) _ ⟨act _,ht t⟩ _ w.act
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left
    (hk.trans (mul_le_mul_of_nonneg_left hty (by positivity))) hL.le)
  have h₂ := (norm_le_mag _).trans (mag_bdd (ht t))
  rw [(backwards_d w hz δ t).deriv]
  apply (spin_bound ..).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (d.approx.freq h (h*t) (action (z₀ t)) • rot (z₀ t)) _).trans
  refine add_le_add ((norm_le_mag _).trans (he t)) ?_
  rw [← sub_smul,norm_smul,rot_norm,Real.norm_eq_abs]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

lemma compare (w : Path d h 1 I) (hz : Differentiable ℝ z₀)
    (ht : ∀ t, action (z₀ t) ≤ I₀) (he : ∀ t, mag (CapDrift.deviation d h z₀ t) ≤ e)
    (hL : 0 < L) (hl : RateBound d h L) (ha : action (z₀ y) = I)
    (hi : zed d h I δ y = z₀ y) (hty : |t-y| ≤ T) :
    ‖z₀ t - zed d h I δ t‖ ≤ loss I₀ L T * e := by
  have h₀ := (Arc.mag_nonnegative _).trans (he t)
  have hr : 0 ≤ bound I₀ := sqrt_nonneg _
  have hT := (abs_nonneg _).trans hty
  have hh (x : ℝ) (hx : x ∈ Metric.closedBall y T) :
      ‖deriv (backwards d h I δ z₀) x‖ ≤ 2*(e+L*(2*bound I₀*e*T)*bound I₀) :=
    backwards_est w hz ht he hL hl ha _ (by rwa [Metric.mem_closedBall,Real.dist_eq] at hx)
  have h₁ := (convex_closedBall y T).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (backwards_d w hz δ x).differentiableAt) hh (Metric.mem_closedBall_self hT)
    (show t ∈ Metric.closedBall y T by rwa [Metric.mem_closedBall,Real.dist_eq])
  have h₂ : spin (-(phase d h 1 I δ t)) (zed d h I δ t) = backwards d h I δ z₀ y := by
    rw [backwards,← hi,zed,zed,spin_polar,spin_polar,neg_add_cancel,neg_add_cancel]
  rw [Real.norm_eq_abs] at h₁
  apply (separation (phase d h 1 I δ t) ..).trans
  rw [h₂]
  apply le_trans (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left hty (by positivity))) zero_le_two)
  unfold loss
  exact le_of_eq (by ring)

def offset (d : Built g c A I₀) (h : ℝ) (Z : Pt) (t : ℝ) :=
  angle Z - d.approx.tPath h 1 (action Z) (h*t)

lemma start (d : Built g c A I₀) (h : ℝ) (Z : Pt) (t : ℝ) :
    zed d h (action Z) (offset d h Z t) t = Z := by
  rw [zed,phase,offset,add_sub_cancel,represent]

end Tangential.CapTrack
