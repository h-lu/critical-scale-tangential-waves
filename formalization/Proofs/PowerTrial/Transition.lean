module
public import Proofs.PowerTrial.Ramp

/-! The derivative cost is small near a zero or on a sufficiently long outer transition. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Ends Deformation MovingTest GrowingFlux PowerForm

variable {q p : Line} {l r e w z x y K B ε : ℝ} {I : Set ℝ}

structure Profile (q : Line) : Prop where
  smooth : ContDiff ℝ ∞ q
  amplitude : ∃ B > 0, ∀ z, |q z| ≤ B
  lipschitz : ∃ B > 0, ∀ z x, |q z - q x| ≤ B * |z-x|

def Transition (q : Line) (K ε x e : ℝ) :=
  0 < e ∧ ∃ B : ℝ, 0 ≤ B ∧ (∀ z, |z-x| ≤ e → |q z| ≤ B) ∧ e * (K/e * B)^2 ≤ ε

lemma profile {V R U : Field} (a : Translation V R U) : Profile (proj R U) := by
  obtain ⟨B,hB,h⟩ := size_bound a.rapid
  obtain ⟨C,hC,hh⟩ := size_bound a.rapid.y
  exact ⟨a.signed,⟨B,hB,fun z => (signed_bound a z).1.trans (h z)⟩,
    ⟨C,hC,line_dist_le (g:=proj R U) (h:=deriv (proj R U))
      (fun z => (a.signed.differentiable (by simp) z).hasDerivAt)
      (fun z => (signed_bound a z).2.trans (hh z))⟩⟩

lemma near (h : Profile q) (hx : q x = 0) (hK : 0 < K) (hε : 0 < ε)
    (hw : 0 < w) : ∃ e ≤ w, Transition q K ε x e := by
  obtain ⟨C,hC,hc⟩ := h.lipschitz
  let e := min w (ε/(K*C)^2)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,min_le_left _ _,he,C*e,by positivity,fun z hz => ?_,?_⟩
  · simpa only [hx,sub_zero] using (hc z x).trans (mul_le_mul_of_nonneg_left hz hC.le)
  rw [show K/e*(C*e) = K*C by field_simp]
  exact (le_div_iff₀ (by positivity : 0 < (K*C)^2)).mp (min_le_right _ _)

lemma far (h : Profile q) (hK : 0 < K) (hε : 0 < ε) :
    ∃ e, 0 < e ∧ ∀ x, Transition q K ε x e := by
  obtain ⟨C,hC,hc⟩ := h.amplitude
  let e := (K*C)^2/ε
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,fun x => ⟨he,C,hC.le,fun z _ => hc z,?_⟩⟩
  unfold e
  exact le_of_eq (by field_simp)

def gradient (p q : Line) (z : ℝ) := (deriv p z * q z)^2

lemma gradient_int (hp : compactLine p) (h : Profile q) : Integrable (gradient p q) :=
  LiftGap.line_sq_int (hp.der.1.continuous.mul h.smooth.continuous) hp.der.2.mul_right

lemma ramp_est {t : ℝ} (he : 0 < e) (hK : 0 < K)
    (hk : ∀ e > 0, ∀ z, |deriv (ramp e) z| ≤ K/e) (hb : |q z| ≤ B) :
    (deriv (ramp e) t * q z)^2 ≤ (K/e * B)^2 := by
  rw [← sq_abs,abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hk _ he t) hb (abs_nonneg _) (by positivity)) _

end Tangential.PowerTrial
