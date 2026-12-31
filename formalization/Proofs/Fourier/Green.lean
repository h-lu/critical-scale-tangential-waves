module
public import Proofs.Fourier.Minimum

/-! Green's second identity with asymmetric integrability requirements.
Only one field needs to have L² first derivatives. In particular the R2
classical kernel domain has no implicit derivative hypothesis. -/
public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {t : Option ℝ} {f g w : Field} {p q : Line}

lemma green_point (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Pt) :
    lap f x * g x - f x * lap g x =
    lap (f*g) x - 2*(dx (f*dx g) x + dy (f*dy g) x) := by
  rw [lap_mul hf hg,dx_mul (hf.differentiable (by decide)) (diff_dx hg),
    dy_mul (hf.differentiable (by decide)) (diff_dy hg)]
  simp only [lap,Pi.add_apply,Pi.mul_apply]
  ring

lemma green_test (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (ha : Allowed t f)
    (hb : Allowed t g) (hp : compactLine p) (hq : testZ t q)
    (he : ∀ x, lap f x * g x - f x * lap g x = w x) :
    (∫ x in region t, w x * tensor p q x) =
    (∫ x in region t, (f*g) x * tensor (deriv (deriv p)) q x) +
    (∫ x in region t, (f*g) x * tensor p (deriv (deriv q)) x) +
    2 * ((∫ x in region t, (f*dx g) x * tensor (deriv p) q x) +
      ∫ x in region t, (f*dy g) x * tensor p (deriv q) x) := by
  have hc := hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have hfg : ContDiff ℝ 2 (f*g) := hf.mul hg
  have hx : ContDiff ℝ 1 (f*dx g) := hc.mul (contDiff_dx hg (by decide))
  have hy : ContDiff ℝ 1 (f*dy g) := hc.mul (contDiff_dy hg (by decide))
  have hax := ha.mul hb.dx
  have hay := ha.mul (hb.dy (hg.differentiable (by decide)))
  have hx' := partial_x_test (partial_x_classical hx) hax hax.dx hp hq
  have hy' := partial_y_test (partial_y_classical hy) hay (hay.dy (hy.differentiable one_ne_zero)) hp hq
  have hi := tensor_int (contDiff_dx (m := 0) hx (by decide)).continuous hp hq
  have hj := tensor_int (contDiff_dy (m := 0) hy (by decide)).continuous hp hq
  have he' : ∀ x, w x * tensor p q x = lap (f*g) x * tensor p q x -
      2 * (dx (f*dx g) x * tensor p q x + dy (f*dy g) x * tensor p q x) := by
    intro x
    rw [← he,green_point hf hg]
    ring
  simp_rw [he']
  have hz : IntegrableOn (fun x => 2 * (dx (f*dx g) x * tensor p q x +
      dy (f*dy g) x * tensor p q x)) (region t) := (hi.add hj).const_mul _
  rw [integral_sub (tensor_int (cont_lap hfg) hp hq) hz,integral_const_mul,
    integral_add hi hj,hx',hy',lap_test hfg (ha.mul hb) hp hq]
  ring

theorem green_zero (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (ha : Allowed t f)
    (hb : Allowed t g) (hi : L2Cell t f) (hj : CellForm t (jet g))
    (hw : IntegrableOn w (region t)) (he : ∀ x, lap f x * g x - f x * lap g x = w x) :
    (∫ x in region t, w x) = 0 := by
  have h0 : IntegrableOn (f*g) (region t) := hi.integrable_mul hj.l2
  have h1 : IntegrableOn (f*dx g) (region t) := hi.integrable_mul hj.pair.1.derL2
  have h2 : IntegrableOn (f*dy g) (region t) := hi.integrable_mul hj.pair.2.derL2
  have H := tensor_limit hw cutoff_lim (cutoffZ_lim t)
  have H' := ((tensor_limit h0 cutoff_second_lim (cutoffZ_lim t)).add
    (tensor_limit h0 cutoff_lim (cutoffZ_second_lim t))).add
    (((tensor_limit h1 cutoff_der_lim (cutoffZ_lim t)).add
      (tensor_limit h2 cutoff_lim (cutoffZ_der_lim t))).const_mul 2)
  simp_rw [green_test hf hg ha hb (cutoff_compact _) (cutoffZ_test _ _) he] at H
  simpa using tendsto_nhds_unique H H'

theorem CellKernel.orthogonal {U : Field} {a b : ℝ}
    (hv : CellKernel t (fun x => U x - a/2) f) (hg : StrongMode t U b g)
    (hne : b ≠ a) : pair t f g = 0 := by
  have hi : IntegrableOn (fun x => (b-a)*(f x*g x)) (region t) :=
    (hv.2.2.1.integrable_mul hg.l2).const_mul _
  have he (x : Pt) : lap f x * g x - f x * lap g x = (b-a)*(f x*g x) := by
    linarith only [congrArg (· * g x) (hv.2.2.2 x),congrArg (f x * ·) (hg.eq x)]
  have h := green_zero hv.1 hg.smooth hv.2.1 hg.allowed hv.2.2.1 hg.form hi he
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

end Tangential

