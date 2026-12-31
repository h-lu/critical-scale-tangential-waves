module
public import Proofs.PeriodicWeak.Derivative

/-! Gaining a derivative for a periodic moment with regular first-order coefficients. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

open MovingTest

variable {n : ℕ} {L D M : Line}

lemma der_prim (hf : Continuous f) (x : ℝ) : HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma primitive_c (hf : ContDiff ℝ n f) : ContDiff ℝ n (prim f) := by
  have he : deriv (prim f) = f := funext fun x => (der_prim hf.continuous x).deriv
  have hd : ContDiff ℝ ((n:ℕ∞ω)+1) (prim f) := by
    rw [contDiff_succ_iff_deriv,he]
    exact ⟨fun x => (der_prim hf.continuous x).differentiableAt,by simp,hf⟩
  exact hd.of_le le_self_add

lemma prim_congr (he : d =ᵐ[volume] D) : prim d = prim D :=
  funext fun _ => intervalIntegral.integral_congr_ae (he.mono fun _ hy _ => hy)

lemma slope_congr (hl : l =ᵐ[volume] L) (hd : d =ᵐ[volume] D) (h C : ℝ) :
    slope h C l d =ᵐ[volume] slope h C L D := by
  filter_upwards [hl] with y hy
  rw [slope,slope,prim_congr hd,hy]

lemma slope_c (hl : ContDiff ℝ n L) (hd : ContDiff ℝ n D) (h C : ℝ) :
    ContDiff ℝ n (slope h C L D) :=
  contDiff_const.mul (((primitive_c hd).sub (contDiff_const.mul hl)).add contDiff_const)

namespace Relation
variable (b : Relation h m l d)
include b

lemma classical (hm : m =ᵐ[volume] M) (hc : Continuous M)
    (hl : l =ᵐ[volume] L) (hl' : Continuous L) (hd : d =ᵐ[volume] D) (hd' : Continuous D) :
    Differentiable ℝ M ∧ ∃ C, deriv M = slope h C L D := by
  obtain ⟨C,hC⟩ := b.slope_exists
  have hs : Continuous (slope h C L D) :=
    continuous_const.mul (((continuous_prim hd'.locallyIntegrable).sub
      (continuous_const.mul hl')).add continuous_const)
  obtain ⟨hf,he⟩ := rep_deriv (hC.congr_ae (ae_restrict_of_ae hm)) hc (slope_congr hl hd h C) hs
  exact ⟨hf,C,he⟩

lemma improve (hl : l =ᵐ[volume] L) (hl' : ContDiff ℝ n L)
    (hd : d =ᵐ[volume] D) (hd' : ContDiff ℝ n D) :
    ContDiff ℝ (n+1 : ℕ) (continuousRep m) := by
  obtain ⟨hf,C,he⟩ := b.classical b.continuous.1 b.continuous.2 hl hl'.continuous hd hd'.continuous
  rw [Nat.cast_succ,contDiff_succ_iff_deriv,he]
  exact ⟨hf,by simp,slope_c hl' hd' _ _⟩

lemma ode (hm : m =ᵐ[volume] M) (hc : Continuous M)
    (hl : l =ᵐ[volume] L) (hl' : Differentiable ℝ L)
    (hd : d =ᵐ[volume] D) (hd' : Continuous D) (y : ℝ) :
    h^2 * deriv (deriv M) y + h * deriv L y = D y := by
  obtain ⟨_,C,he⟩ := b.classical hm hc hl hl'.continuous hd hd'
  have he' : HasDerivAt (slope h C L D) ((h^2)⁻¹ * (D y - h * deriv L y)) y :=
    (((der_prim hd' y).sub ((hl' y).hasDerivAt.const_mul h)).add_const C).const_mul _
  rw [he,he'.deriv,mul_inv_cancel_left₀ (pow_ne_zero _ b.pos.ne'),sub_add_cancel]

end Relation

end Tangential.PeriodicWeak
