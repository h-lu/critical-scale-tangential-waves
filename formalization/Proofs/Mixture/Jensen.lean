module
public import Proofs.Mixture.Ceiling

/-! Gaussian averaging of a mixture and its supporting-line inequality.
The latter uses only the first moment, and works for an arbitrary finite
mass including mass zero. -/
@[expose] public noncomputable section
namespace Tangential.Mixture
open Set MeasureTheory Filter
open scoped Topology ContDiff
variable {f : Line} {w : Field} {μ : Measure ℝ} {b p t z : ℝ}

def response (b t : ℝ) := 1 / Real.sqrt (1+t/b)

lemma response_int (h : GaussianMoments f μ) (hb : 0 < b) : Integrable (response b) μ := by
  let := h.finite
  refine (integrable_const (1:ℝ)).mono' (show Measurable (response b) by unfold response; fun_prop).aestronglyMeasurable ?_
  filter_upwards [h.ae] with t ht
  have hh : 1 ≤ Real.sqrt (1+t/b) :=
    Real.le_sqrt_of_sq_le (by nlinarith [div_nonneg ht hb.le])
  rw [Real.norm_eq_abs,response,abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one hh

lemma response_eq (h : GaussianMoments (fun s => w (s,z)) μ) (hb : 0 < b) :
    avg b w z = ∫ t, response b t ∂μ := by
  let := h.finite
  let g := fun s t => rho b s * gaussian t s
  have hi : Integrable (Function.uncurry g) (volume.prod μ) := by
    have h1 : Continuous (rho b) := continuous_iff_continuousAt.mpr fun x => (rho_deriv b x).continuousAt
    have h2 : Continuous (Function.uncurry g) := by
      unfold g Function.uncurry gaussian
      fun_prop
    refine ((rho_int hb).mul_prod (integrable_const (1:ℝ))).mono' h2.aestronglyMeasurable ?_
    have hm : ∀ᵐ x : Pt ∂volume.prod μ, 0 ≤ x.2 := Measure.quasiMeasurePreserving_snd.ae h.ae
    filter_upwards [hm] with x hx
    change ‖rho b x.1 * gaussian x.2 x.1‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (rho_pos hb _) (gaussian_pos _ _))]
    exact mul_le_mul_of_nonneg_left (gaussian_le_one hx _) (rho_pos hb _).le
  calc
    _ = ∫ s, ∫ t, g s t ∂μ := by
      apply integral_congr_ae
      filter_upwards with s
      change rho b s*w (s,z) = _
      unfold g
      rw [integral_const_mul]
      exact congrArg (rho b s * ·) (h.mass s)
    _ = ∫ t, ∫ s, g s t ∂volume ∂μ := integral_integral_swap hi
    _ = _ := integral_congr_ae (h.ae.mono fun _ ht => rho_gaussian hb ht)

lemma response_tangent (hb : 0 < b) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    let r := Real.sqrt (1+p/b)
    1 - (t-p)/(2*(b+p)) ≤ r * response b t := by
  have h1 : 0 < 1+p/b := by positivity
  have h2 : 0 < 1+t/b := by positivity
  let r := Real.sqrt (1+p/b)
  let x := Real.sqrt (1+t/b)
  have hr : 0 < r := Real.sqrt_pos.mpr h1
  have hx : 0 < x := Real.sqrt_pos.mpr h2
  have he : b*r^2 = b+p := by rw [show r^2 = _ from Real.sq_sqrt h1.le]; field_simp
  have he' : b*x^2 = b+t := by rw [show x^2 = _ from Real.sq_sqrt h2.le]; field_simp
  change 1-(t-p)/(2*(b+p)) ≤ r*(1/x)
  rw [← he,show t-p = b*(x^2-r^2) by linarith only [he,he']]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (x-r)) (show 0 ≤ x+2*r by positivity)]

lemma jensen (h : GaussianMoments (fun s => w (s,z)) μ) (hb : 0 < b) (hp : 0 ≤ p)
    (hm : data w 1 z ≤ p * data w 0 z) :
    data w 0 z ≤ Real.sqrt (1+p/b) * avg b w z := by
  let := h.finite
  have h0 : data w 0 z = ∫ _ : ℝ, (1:ℝ) ∂μ := by
    rw [data_eq,h.moment_zero]; simp
  have h1 : data w 1 z = ∫ t, t ∂μ := by
    rw [data_eq,h.moment_zero]; simp
  have hi := (h.integrable_id.sub ((integrable_const (1:ℝ) (μ := μ)).const_mul p)).div_const (2*(b+p))
  have hh := integral_mono_ae ((integrable_const (1:ℝ)).sub hi)
    ((response_int h hb).const_mul (Real.sqrt (1+p/b))) (h.ae.mono fun t ht => by
      simp only [Pi.sub_apply,mul_one]
      exact response_tangent hb hp ht)
  rw [integral_sub' (integrable_const (1:ℝ)) hi,integral_div,integral_sub' h.integrable_id
    ((integrable_const (1:ℝ)).const_mul p),integral_const_mul,← h0,← h1,integral_const_mul,
    ← response_eq h hb] at hh
  linarith only [hh,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm)
    (by positivity : 0 ≤ 2*(b+p))]


lemma scalar_root {M : ℝ} (hm : 0 ≤ M)
    (hh : M ≤ Real.sqrt (1+root M/b₀) * (11/5)) : root M < 11/5 := by
  obtain ⟨hp,_,he⟩ := root_props hm
  have hq := mul_le_mul_of_nonneg_right hh hp.le
  rw [show M*root M = 2*root M^2-1/2 by linarith only [he]] at hq
  have hb : 0 ≤ 1+root M/b₀ := by have := b_pos; positivity
  by_contra! hn
  have h2 := pow_le_pow_left₀ (by nlinarith : 0 ≤ 2*root M^2-1/2) hq 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hb] at h2
  unfold b₀ at h2
  have hi : 0 ≤ root M - 11/5 := sub_nonneg.mpr hn
  have h3 : 0 < 4*(root M-11/5)^4 + 1342/45*(root M-11/5)^3 +
      5537/75*(root M-11/5)^2 + 4664/75*(root M-11/5) + 16129/4500 := by positivity
  linarith only [h3,h2]

variable {c : Cells}

lemma root_bound (hw : c.NormalizedDeficit w) (hc : c.Lines) : root (peak w) < 11/5 := by
  have hp := peak_nonneg hw
  apply scalar_root hp
  apply csSup_le (univ_nonempty.image _)
  rintro _ ⟨x,_,rfl⟩
  dsimp only
  rw [abs_of_nonneg (hw.nonneg x)]
  obtain ⟨μ,h⟩ := hw.moments hc x.2
  exact (hw.max_normal hc x).trans
    ((jensen h b_pos (root_props hp).1.le (axis_bound hw hc _)).trans
      (mul_le_mul_of_nonneg_left (ceiling hw hc _) (Real.sqrt_nonneg _)))

theorem second_term (hw : c.NormalizedDeficit w) (hc : c.Lines) (z : ℝ) :
    data w 1 z ≤ 11/5 * data w 0 z :=
  (axis_bound hw hc z).trans (mul_le_mul_of_nonneg_right
    (root_bound hw hc).le (hw.nonneg (0,z)))

end Tangential.Mixture
