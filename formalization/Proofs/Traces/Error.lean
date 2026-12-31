module
public import Proofs.Traces.Operator

/-! Explicit constants for continuation in the physical mass norm. -/
public noncomputable section
namespace Tangential.Certificate.Panel
open Galerkin PeriodLaw Set Real
variable {v : Panel} {δ j a t T : ℝ} {V : Line} {c : Cells}

lemma error_square {x y : ℝ} (h : |x-y| ≤ 4/10^7) :
    x^2 ≤ 4/3*y^2 + 4*(4/10^7)^2 := by
  have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith only [hs,sq_nonneg (3*x-4*y)]

private lemma physical_error (hδ : 1/10 ≤ δ) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (hT : T ≤ 10*j) :
    18*T * (4/3*(δ^4/(10^6*j)) + 4*(4/10^7)^2) ≤ (δ^2/64)^2 := by
  have hp : 0 < j := by linarith
  have hh := pow_le_pow_left₀ (by norm_num) hδ 4
  rw [mul_add]
  have h₁ : 18*T * (4/3*(δ^4/(10^6*j))) ≤ 240*(δ^4/10^6) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 18))
      (by positivity : 0 ≤ 4/3*(δ^4/(10^6*j)))).trans_eq (by field_simp; ring)
  linarith only [h₁,hh,hT,hj']

namespace Legal
variable (h : v.Legal δ j a)
include h

lemma param (ht : |t| ≤ 1) : v.k t ∈ Icc ((v.lo:ℝ)/1000) ((v.hi:ℝ)/1000) := by
  have hh : (v.lo:ℝ) < v.hi := by exact_mod_cast h.strict
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  rw [k]
  constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le)
    (show 0 ≤ 1+t by linarith),mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr ht₂)]

lemma kpos (ht : |t| ≤ 1) : 0 < v.k t := by
  have hh : 0 < (v.lo:ℝ) := by exact_mod_cast h.pos
  exact lt_of_lt_of_le (by positivity) (h.param ht).1

lemma period_bound (ht : |t| ≤ 1) (he : v.k t*T = tau) : 2 ≤ T ∧ T ≤ 10*j := by
  have hk := h.kpos ht
  have hh : (v.hi:ℝ) ≤ 2000 := by exact_mod_cast h.top
  have ha := h.param ht
  constructor
  · apply le_of_mul_le_mul_left _ hk
    rw [he,tau]
    linarith only [pi_lo,hh,ha.2]
  apply le_of_mul_le_mul_left _ hk
  rw [he,tau]
  linarith only [pi_hi,h.length,mul_le_mul_of_nonneg_right ha.1
    (show 0 ≤ j by linarith [h.jlow])]

lemma avg_bound (hV : IsUpper V) (ht : |t| ≤ 1) :
    avg (fun p => v.trueR V t p ^ 2) ≤ 4/3*(δ^4/(10^6*j)) + 4*(4/10^7)^2 := by
  let g : Field := fun p => 4/3 * (v.R t p ^ 2)
  let u : Field := fun _ => 4*(4/10^7)^2
  have hg : Continuous g := continuous_const.mul ((v.R_cont t).pow 2)
  have hu : Continuous u := continuous_const
  have he := avg_le (f:=fun p => v.trueR V t p ^ 2) ((v.trueR_cont hV t).pow 2) (hg.add hu)
    (fun p hp => error_square (h.exact_error hV ht p hp))
  rw [avg_add hg hu,avg_line (f:=fun _ => 4*(4/10^7)^2) continuous_const] at he
  unfold g at he
  rw [avg_const,intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he,h.residual ht]

lemma norm_error (hV : IsUpper V) (ht : |t| ≤ 1) (he : v.k t*T = tau) :
    N T (defect V (physical (v.k t) (v.W unit t))) ≤ δ^2/64 := by
  have hm := h.modes t
  have hi := (hm.dom hV he).defect_mass (show BoundedField _ from ⟨_,h.bound ht _⟩)
  rw [hm.defect_eq] at hi ⊢
  obtain ⟨h₀,hT⟩ := h.period_bound ht he
  have hp : 0 < T := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  change N T (physical (v.k t) (v.trueR V t))^2 ≤ _
  rw [norm_sq (v.trueR_cont hV t) (v.trueR_even hV t) (h.kpos ht) he hi]
  exact (mul_le_mul_of_nonneg_left (h.avg_bound hV ht) (by positivity)).trans
    (physical_error h.gap h.jlow h.jhigh hT)

lemma norm_lower (hV : IsUpper V) (ht : |t| ≤ 1) (he : v.k t*T = tau) :
    1/4 ≤ N T (physical (v.k t) (v.W unit t)) := by
  have hl := h.mean.trans (predict_mean 38 h.dim ht)
  have hh : (1/20:ℝ)^2 ≤ avg (fun x => v.W unit t x^2) :=
    (pow_le_pow_left₀ (by norm_num) hl 2).trans (avg_sq_ge (v.cont unit t))
  apply le_of_sq_le_sq _ (massNorm_nonneg ..)
  rw [(h.modes t).mass_eq hV (h.kpos ht) he]
  have hb := (h.period_bound ht he).1
  exact (show (1/4:ℝ)^2 ≤ 18*2*(1/20)^2 by norm_num).trans
    (mul_le_mul (by linarith) hh (by positivity) (by linarith))

theorem trial (hc : c.Lines) (ht : |t| ≤ 1) (he : v.k t*T = tau)
    (hs : Second c.upper T (physical (v.k t) (v.W unit t)) δ) :
    Trial c.upper T δ (physical (v.k t) (v.W unit t)) := by
  have hv := hc.isUpper
  have hm := (h.modes t).dom hv he
  have hr := h.norm_error hv ht he
  have hn := h.norm_lower hv ht he
  have hb := h.bound ht (v.k t)
  have hT := (h.period_bound ht he).1
  have hp : 0 < δ := by linarith [h.gap]
  have hd := h.small
  refine ⟨hT,hp,by linarith,hm,hb,hr,hs.gap hc (by linarith) hp hm ⟨_,hb⟩
    (by linarith) ?_⟩
  have ht' := mul_le_mul (show 4/10 ≤ 1-δ by linarith) hn (by norm_num) (by linarith)
  linarith only [ht',hr,pow_le_pow_left₀ hp.le hd 2]

end Legal
end Tangential.Certificate.Panel
