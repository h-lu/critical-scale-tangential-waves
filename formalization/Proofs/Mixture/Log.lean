module
public import Proofs.Mixture.Eigenvalue

/-! Strict log-concavity of the positive mode. The signed Wronskian
decreases to zero on the right half-line. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set Filter
open scoped Topology ContDiff

def slopeMode (c : Cells) : Line := fun s => -(deriv c.φplus s / c.φplus s)

namespace Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma mode_pos (s : ℝ) : 0 < c.φplus s := hc.upper_mode.2.2 s
lemma mode_smooth : ContDiff ℝ ∞ c.φplus := hc.upper_mode.1.smooth hc.1

lemma wr_slope (s : ℝ) : HasDerivAt (wr c.φplus (deriv c.φplus))
    (-2*deriv c.upper s*c.φplus s^2) s := by
  have h := hc.upper_mode.1
  have he : deriv (deriv c.φplus) = fun t => (2*c.upper t-c.μ^2)*c.φplus t :=
    funext fun _ => (h.dd _).deriv
  have h1 := (hc.isUpper.smooth.differentiable (by simp) s).hasDerivAt
  have hd := (((h1.const_mul 2).sub_const (c.μ^2)).fun_mul (h.du s))
  rw [← he] at hd
  convert wr_deriv (h.du s).differentiableAt (h.dd s).differentiableAt (h.dd s) hd using 1
  ring

lemma wr_pos (s : ℝ) (hs : 0 ≤ s) : 0 < wr c.φplus (deriv c.φplus) s := by
  have h := hc.upper_mode.1
  have ht := h.limits hc.isUpper.confines
  have hd : StrictAntiOn (wr c.φplus (deriv c.φplus)) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun s _ => (hc.wr_slope s).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    rw [(hc.wr_slope t).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (hc.isUpper.increasing t ht)) (sq_pos_of_pos (hc.mode_pos t))
  exact strictAnti_tendsto_pos hd (wr_lim ht
    ⟨ht.2,(h.second_decay hc.isUpper.confines hc.1).limit⟩) s hs

lemma slopeMode_smooth : ContDiff ℝ ∞ c.slopeMode :=
  (((show ContDiff ℝ (∞+1) c.φplus by simpa using hc.mode_smooth).deriv').div hc.mode_smooth (fun t => (hc.mode_pos t).ne')).neg

lemma slopeMode_zero : c.slopeMode 0 = 0 := by simp [slopeMode,hc.mode_center]

lemma slopeMode_deriv (t : ℝ) : HasDerivAt c.slopeMode
    (wr c.φplus (deriv c.φplus) t / c.φplus t ^ 2) t := by
  have h := hc.upper_mode.1
  convert (((h.dd t).differentiableAt.hasDerivAt).fun_div (h.du t) (hc.mode_pos t).ne').fun_neg
    using 1 <;> try rfl
  unfold wr; ring

lemma slopeMode_rising (t : ℝ) (ht : 0 ≤ t) : 0 < deriv c.slopeMode t := by
  rw [(hc.slopeMode_deriv t).deriv]
  exact div_pos (hc.wr_pos t ht) (sq_pos_of_pos (hc.mode_pos t))

lemma slopeMode_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ c.slopeMode s := by
  have hm : MonotoneOn c.slopeMode (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hc.slopeMode_smooth.continuous.continuousOn
      (hc.slopeMode_smooth.differentiable (by simp)).differentiableOn
      (fun x hx => (hc.slopeMode_rising x (interior_subset hx)).le)
  exact hc.slopeMode_zero.ge.trans (hm self_mem_Ici hs hs)

lemma slopeMode_eq (t : ℝ) :
    deriv c.slopeMode t = c.slopeMode t^2 - 2*c.upper t + c.μ^2 := by
  have hp := hc.mode_pos t
  rw [(hc.slopeMode_deriv _).deriv,wr,(hc.upper_mode.1.dd _).deriv,slopeMode]
  field_simp
  ring

lemma slopeMode_d2 (t : ℝ) :
    deriv (deriv c.slopeMode) t = 2*c.slopeMode t * deriv c.slopeMode t - 2*deriv c.upper t := by
  have hd := (hc.slopeMode_smooth.differentiable (by simp) t).hasDerivAt
  have hv := (hc.isUpper.smooth.differentiable (by simp) t).hasDerivAt
  have he : deriv c.slopeMode = fun x => c.slopeMode x^2 - 2*c.upper x + c.μ^2 :=
    funext fun _ => hc.slopeMode_eq _
  rw [he,(((hd.fun_pow 2).fun_sub (hv.const_mul 2)).add_const _).deriv]
  norm_num
  rw [hc.slopeMode_eq]
  exact Or.inl rfl


lemma mode_decreasing : AntitoneOn c.φplus (Ici 0) := by
  have hd := hc.mode_smooth.differentiable (by simp)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
  intro s hs
  have hh := hc.slopeMode_nonneg s (interior_subset hs)
  rw [slopeMode,neg_nonneg,div_nonpos_iff] at hh
  exact hh.elim (fun h => ((hc.mode_pos _).not_ge h.2).elim) (fun h => h.1)

lemma slopeMode_le (s : ℝ) (hs : 0 ≤ s) :
    c.slopeMode s ≤ 1+2*c.upper (s+1) := by
  have h := hc.upper_mode.1
  obtain ⟨t,ht,h1⟩ := mv_step (fun t _ => h.du t) (lt_add_one s)
  obtain ⟨u,hu,h2⟩ := mv_step (v := fun t => (2*c.upper t-c.μ^2)*c.φplus t)
    (fun t _ => h.dd t) ht.1
  have hv := hc.isUpper.pos (s+1)
  have hs' := hs.trans hu.1.le
  have hu' := hu.2.trans ht.2
  have h3 : (t-s)*((2*c.upper u-c.μ^2)*c.φplus u) ≤ 2*c.upper (s+1)*c.φplus s := by
    calc
      _ ≤ (t-s)*(2*c.upper (s+1)*c.φplus s) := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.1.le)
        have hp := hc.isUpper.mono hs' (hs'.trans hu'.le) hu'
        exact mul_le_mul (by linarith [sq_nonneg c.μ]) (hc.mode_decreasing hs hs' hu.1.le)
          (hc.mode_pos u).le (by positivity)
      _ ≤ _ := mul_le_of_le_one_left (mul_pos (by positivity) (hc.mode_pos s)).le
        (by linarith [ht.2])
  rw [slopeMode,← neg_div,div_le_iff₀ (hc.mode_pos s)]
  rw [add_sub_cancel_left,one_mul] at h1
  linarith only [h1,h2,h3,hc.mode_pos (s+1)]

end Lines
end Tangential.Cells
