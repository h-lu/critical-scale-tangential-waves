module
public import Proofs.WaveSignal.Error

/-! Stability of the derivative-pair test under the uniform errors, with transfer to physical arclength. -/
@[expose] public noncomputable section
namespace Tangential.WaveSignal
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveTrial WaveParam CylPath PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {φ : Profile} {F G : ℝ → Profile}
  {f : Line} {u v : Field} {i j : ℕ}

lemma keep {z v w : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hr : 0 < r)
    (hk : a ≤ K) (hz : |z| ≤ 1) (hv : μ ≤ z*v)
    (hw : |w-K*(r*v)| ≤ e) :
    a*r*μ - e ≤ z*w := by
  have hu : |z*(w-K*(r*v))| ≤ e := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hw
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hk hr.le) hv hμ.le
    (mul_pos (ha.trans_le hk) hr).le
  linarith only [ht,(abs_le.mp hu).1]

lemma rotated (hm : ∀ y I α, I ∈ Icc 0 I₀ →
      μ ≤ -sin α * slope d y I α ∨ μ ≤ -cos α * bend d y I α)
    (hμ : 0 < μ) (ha : 0 < a) (hi : I ∈ Ioc 0 I₀) (hk : a ≤ CylPath.rate d h 1 I (h*t))
    {b : Bool} (he : e < min a (a^2)*√(2*I)*μ) (hf : Approx d h I δ t b e) :
    0 < -sin (phase d h 1 I δ t) * deriv (scan (observed d b h I δ) h) t ∨
    0 < -cos (phase d h 1 I δ t) * deriv (deriv (scan (observed d b h I δ) h)) t := by
  have hr := Real.sqrt_pos.mpr (mul_pos two_pos hi.1)
  have hl := lt_min ha (pow_pos ha 2)
  rcases hm (h*t) I (phase d h 1 I δ t) (Ioc_subset_Icc_self hi) with hx|hx
  · exact Or.inl ((sub_pos.mpr he).trans_le (keep hμ hl hr ((min_le_left ..).trans hk)
      (by rw [abs_neg]; exact abs_sin_le_one _) hx hf.1))
  exact Or.inr ((sub_pos.mpr he).trans_le (keep hμ hl hr ((min_le_right ..).trans
    (pow_le_pow_left₀ ha.le hk 2)) (by rw [abs_neg]; exact abs_cos_le_one _) hx hf.2))

lemma scan_one (f : Line) (h : ℝ) : deriv (scan f h) = fun t => h*deriv f (h*t) :=
  funext fun t => deriv_comp_mul_left h f t

lemma scan_two (f : Line) (h t : ℝ) :
    deriv (deriv (scan f h)) t = h^2 * deriv (deriv f) (h*t) := by
  rw [scan_one,deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,sq,mul_assoc]

lemma transfer_test (hh : 0 < h) (θ : Line) (ht : WaveTurns.Test (scan f h) θ) :
    WaveTurns.Test f (fun y => θ (y/h)) := by
  intro y
  have he := ht (y/h)
  rw [scan_two] at he
  simp only [scan_one,mul_div_cancel₀ _ hh.ne'] at he
  rw [mul_left_comm _ h,mul_left_comm _ (h^2)] at he
  exact he.imp (fun h => pos_of_mul_pos_right h hh.le)
    (fun h => pos_of_mul_pos_right h (sq_nonneg _))

lemma counted (z : Circuit d h 1 I n) (δ : ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f g.ell)
    (ht : WaveTurns.Test (scan f h) (phase d h 1 I δ)) :
    Maxima f g.ell n ∧ Minima f g.ell n := by
  apply WaveTurns.count d.geo.length hf hp
    ((z.smooth δ).continuous.comp (continuous_id.div_const h)) _ (transfer_test z.pos _ ht)
  intro y
  dsimp only [Function.comp_apply,id]
  rw [add_div,z.increment]

end Tangential.WaveSignal
