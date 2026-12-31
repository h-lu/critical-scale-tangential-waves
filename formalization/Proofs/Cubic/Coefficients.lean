module
public import Proofs.Cubic.Classical

/-! Pointwise bounds in the normal spectral basis.  The odd modes drop
out before the even spectral gap is invoked. -/
public noncomputable section
namespace Tangential.Cells.Lines
open MeasureTheory LineForm
open scoped RealInnerProductSpace
variable {c : Cells} {e : Line} {r : ℝ} (hc : c.Lines)
include hc

lemma odd_projection (he : LineMode c.lower r e) (h0 : e 0 = 0) :
    (∫ s, c.φ s^2*e s) = 0 := by
  have hv := he.reflect hc.lower_confines
  have hr : (fun s => e (-s)) = (-1:ℝ) • e := by
    refine hv.match_Cauchy hc.lower_confines he (s:=0) (by simp [h0]) ?_
    rw [he.reflect_deriv]; simp
  have hh : ∀ s, e (-s) = -e s := fun s => by simpa using congrFun hr s
  have hi := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun s => c.φ s^2*e s)
  simp only [hc.phi_even,hh,mul_neg,integral_neg] at hi
  exact eq_zero_of_neg_eq hi

lemma first_projection (he : LineMode c.lower (-c.a) e) :
    (∫ s, c.φ s^2*e s) = c.q₀ * (∫ s, c.φ s*e s) := by
  obtain ⟨d,rfl⟩ := he.simple hc.lower_confines hc.lower_mode.1
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ d,← pow_succ,← sq]
  rw [integral_const_mul,integral_const_mul,hc.lower_mode.2.1,q₀]
  ring

lemma coeff_bound (he : LineMode c.lower r e) {u v : ℝ}
    (h₀ : r*u = ∫ s, c.φ s^2*e s)
    (h₄ : (r+4*c.a)*v = ∫ s, c.φ s^2*e s) :
    c.a*(2*u+v)*(∫ s, c.φ s^2*e s) ≤
      (11/3)*(∫ s, c.φ s^2*e s)^2 - (16/3)*c.q₀^2*(∫ s, c.φ s*e s)^2 := by
  let x := ∫ s, c.φ s^2*e s
  have hp := hc.a_pos
  have h₁ : -c.a ≤ r := (hc.lower_level he).elim (fun h => h.ge) (fun h => by linarith)
  have hv : c.a*v*x ≤ x^2/3 := by
    unfold x
    rw [← h₄]
    have hh : 0 ≤ (r+4*c.a)*(r+c.a)*v^2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith only [hh]
  have hu : c.a*u*x ≤ (5/3)*x^2 - (8/3)*c.q₀^2*(∫ s, c.φ s*e s)^2 := by
    by_cases hr : -c.a = r
    · subst r
      have hh : x = c.q₀*(∫ s, c.φ s*e s) := hc.first_projection he
      have h' : -c.a*u = x := h₀
      rw [mul_assoc (8/3),← mul_pow,← hh]
      linarith only [congrArg (· * x) h']
    rw [hc.lower_mode.1.orthogonal he hc.lower_confines hr]
    by_cases hz : e 0 = 0
    · simp [x,hc.odd_projection he hz]
    have hh := hc.even_comparison he hr hz
    have he' : 0 ≤ r*(5*r-3*c.a)*u^2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    unfold x
    rw [← h₀]
    linarith only [he']
  unfold x at hu hv
  linarith only [hu,hv]

theorem normal_coeff_bound {A : LineForm.Weight} {d κ : ℝ} {u v z : graph A}
    (hd : ∀ s, 1+A s^2 = 2*c.lower s+d)
    (h₀ : Resolves u (d-0*c.a) hc.sqVec) (h₄ : Resolves v (d-4*c.a) hc.sqVec)
    (he : Eigen z κ) (hn : ‖J A z‖ = 1) :
    c.a*(2*⟪J A u,J A z⟫+⟪J A v,J A z⟫)*⟪J A z,hc.sqVec⟫ ≤
      11/3*(⟪hc.sqVec,J A z⟫*⟪J A z,hc.sqVec⟫) -
      16/3*c.q₀^2*(⟪hc.phiVec,J A z⟫*⟪J A z,hc.phiVec⟫) := by
  have h := h₀.coeff he
  have h' := h₄.coeff he
  rw [inner_ae hc.sqVec_ae (rep_ae _)] at h h'
  rw [real_inner_comm hc.sqVec (J A z),real_inner_comm hc.phiVec (J A z),
    inner_ae hc.sqVec_ae (rep_ae _),inner_ae hc.phiVec_ae (rep_ae _),← sq,← sq]
  apply hc.coeff_bound (he.mode hn hd).1
  · simpa using h
  · linarith only [h']

end Tangential.Cells.Lines
