module
public import Proofs.ModeDecay.Walls
public import Proofs.Decay.Exponential

/-! Comparison on both sides of a reflected mode, with a freely chosen exponential rate. -/
@[expose] public noncomputable section
namespace Tangential.ModeDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall TubeSource TubeWeak
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C D B M k r δ η : ℝ} {f V u R : Field} {w : Deformation.Double}
  {A : ℝ → Field} {cell : Cells}


lemma comparison (b : Decay.Weight g) (m : ClassicalMode g h R V η w f)
    (hk : 0 < k) (hh : h ≤ k) (hD : 0 < D) (hB : 0 < B)
    (hl : ∀ x ∈ g.closed, |f x| ≤ B)
    (ht : ∀ x ∈ g.Ω, δ < |g.q x| → 2 * √h < g.distCurve x ∧ 1 + k^2 * b.K ≤ V x)
    (he : D = B * exp (δ / (h/k) + 1)) :
    ∀ x ∈ g.closed, |f x| ≤ b.shield (h/k) D x := by
  have hg := m.setup.geo
  have hp := m.setup.pos
  have hs := div_pos hp hk
  have hr (σ : ℝ) (hσ : ∀ z : ℝ, σ * z ≤ |z|) :
      ∀ x ∈ g.closed, (σ • f) x ≤ b.shield (h/k) D x := by
    apply (domain hg).compare (classical_of_smooth (m.smooth.const_smul σ))
      (classical_of_smooth (b.smooth_shield _ _))
      ((domain hg).neumann_mul _ (classical_of_smooth m.smooth) m.neumann)
      (b.neumann hg _ _) (div_pos one_pos (sq_pos_of_pos hp))
    intro x hx hx'
    have hd : δ < |g.q x| := by
      by_contra! hv
      apply hx'.not_ge
      rw [he]
      exact (hσ _).trans ((hl x (subset_closure hx)).trans
        (b.near hs hB x (subset_closure hx) (div_le_div_of_nonneg_right hv hs.le)))
    obtain ⟨ho,hv⟩ := ht x hx hd
    have hz := m.far hx ho
    have hz' : V x * (σ • f) x = h^2 * lap (σ • f) x := by
      rw [lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      unfold TubeLap.op at hz
      linarith only [congrArg (σ * ·) hz]
    have hm := mul_le_mul_of_nonneg_left
      (b.lap_le hg hs ((div_le_one hk).mpr hh) hD x hx) (sq_nonneg k)
    rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ hk.ne'] at hm
    have hnn := b.nonnegative (h/k) hD x
    have hk' := mul_nonneg (sq_nonneg k) (zero_le_one.trans b.large)
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hp)]
    change V x * (σ • f x) = h^2 * lap (fun y => σ • f y) x at hz'
    linarith only [hz',hm,hnn,mul_le_mul_of_nonneg_left hx'.le hk',
      mul_le_mul_of_nonneg_right hv (hnn.trans hx'.le)]
  intro x hx
  exact abs_le.mpr ⟨by simpa using neg_le.mp (show -f x ≤ _ by
    simpa using hr (-1) (by intro z; simpa using neg_le_abs z) x hx),
    by simpa using hr 1 (by intro z; simpa using le_abs_self z) x hx⟩

end Tangential.ModeDecay
