module
public import Proofs.Cubic.Log

/-! A one-dimensional proof of the sharp fourth moment estimate.
The polynomial primitive vanishes at the peak and at zero. Its
derivative changes sign at the half-height, where we freeze the
increasing negative logarithmic derivative. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set Filter MeasureTheory
open scoped Topology
variable {c : Cells}

def momentDiff (c : Cells) : Line := fun s =>
  c.φ s ^ 2 * (c.φ s - c.φ 0) * (c.φ s - c.φ 0/2)
def momentFlux (c : Cells) : Line := fun s =>
  deriv c.φ s * c.φ s * (c.φ s - c.φ 0) * (c.φ s - c.φ 0/2)

namespace Lines
variable (hc : c.Lines)
include hc

lemma phi_cube : Integrable (fun s => c.φ s^3) := by
  have h := hc.phi_rapid
  simpa only [pow_succ,pow_zero,one_mul,Pi.mul_def] using ((h.mul h).mul h).int
lemma phi_four : Integrable (fun s => c.φ s^4) := by
  have h := hc.phi_rapid
  simpa only [pow_succ,pow_zero,one_mul,Pi.mul_def] using (((h.mul h).mul h).mul h).int
lemma q₀_pos : 0 < c.q₀ :=
  integral_pos_of_integrable_nonneg_ne_zero (hc.phi_smooth.continuous.pow 3)
    hc.phi_cube (fun s => (pow_pos (hc.phi_pos s) _).le) (x:=0) (pow_pos (hc.phi_pos _) _).ne'

lemma half_height : ∃ t, 0 < t ∧ c.φ t = c.φ 0 / 2 := by
  have h := hc.phi_pos 0
  obtain ⟨R,hR,h'⟩ := (eventually_gt_atTop (0:ℝ) |>.and
    ((hc.lower_mode.1.limits hc.lower_confines).1.eventually (gt_mem_nhds (half_pos h)))).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hR.le hc.phi_smooth.continuous.continuousOn
    (show c.φ 0/2 ∈ Icc (c.φ R) (c.φ 0) from ⟨h'.le,by linarith⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by rintro rfl; linarith),he⟩

lemma moment_flux : Integrable c.momentFlux ∧ (∫ s in Ioi 0, c.momentFlux s) = 0 := by
  let F : Line := fun s => c.φ s^2 * (c.φ s - c.φ 0)^2/4
  have h := hc.phi_rapid
  have hd : Data.RapidLine (deriv c.φ) :=
    ⟨hc.lower_mode.1.first_decay hc.lower_confines hc.2.1⟩
  have hi : Integrable c.momentFlux := by
    have hr := hd.mul h
    have hg := (hr.mul h).sub (hr.scale (c.φ 0))
    have eq : c.momentFlux = (deriv c.φ*c.φ*c.φ - c.φ 0 • (deriv c.φ*c.φ))*c.φ -
        (c.φ 0/2) • (deriv c.φ*c.φ*c.φ - c.φ 0 • (deriv c.φ*c.φ)) := by
      ext s
      simp only [momentFlux,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact ((hg.mul h).sub (hg.scale _)).int
  have he (s : ℝ) : HasDerivAt F (c.momentFlux s) s := by
    have hu := hc.lower_mode.1.du s
    convert ((hu.pow 2).mul ((hu.sub_const (c.φ 0)).pow 2)).div_const 4 using 1
    unfold momentFlux
    norm_num; ring
  have ht := (hc.lower_mode.1.limits hc.lower_confines).1
  have ht' : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((ht.pow 2).mul ((ht.sub_const (c.φ 0)).pow 2)).div_const 4
  refine ⟨hi,?_⟩
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun s _ => he s) hi.integrableOn ht'

lemma moment_int : Integrable c.momentDiff ∧
    (∫ s, c.momentDiff s) = (∫ s, c.φ s ^ 4) - (3*c.φ 0/2)*c.q₀ + c.φ 0^2/2 := by
  have h := hc.lower_mode.1
  have h₂ := h.2.1.integrable_sq
  have he : c.momentDiff = fun s =>
      c.φ s^4 - (3*c.φ 0/2)*c.φ s^3 + (c.φ 0^2/2)*c.φ s^2 := by
    ext s; unfold momentDiff; ring
  rw [he]
  have h₁ : Integrable (fun s => c.φ s^4 - (3*c.φ 0/2)*c.φ s^3) := hc.phi_four.sub (hc.phi_cube.const_mul (3*c.φ 0/2))
  refine ⟨h₁.add (h₂.const_mul _),?_⟩
  dsimp only
  rw [integral_add h₁ (h₂.const_mul _),integral_sub hc.phi_four (hc.phi_cube.const_mul _),
    integral_const_mul,integral_const_mul,hc.lower_mode.2.1,mul_one,q₀]

lemma moment_nonpos : (∫ s, c.momentDiff s) ≤ 0 := by
  obtain ⟨t,ht,he⟩ := hc.half_height
  have hm := hc.logSlope_increasing
  have hp := hc.logSlope_zero.symm.trans_lt (hm self_mem_Ici ht.le ht)
  have heq (s : ℝ) : -c.momentFlux s = c.logSlope s*c.momentDiff s := by
    unfold momentFlux logSlope momentDiff
    field_simp [(hc.phi_pos s).ne']
  have hle (s : ℝ) (hs : 0 < s) : c.logSlope t*c.momentDiff s ≤ -c.momentFlux s := by
    rw [heq]
    have hu := hc.phi_decreasing self_mem_Ici hs.le hs.le
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c.φ s)) (sub_nonpos.mpr hu)
    rcases le_total s t with h|h
    · exact mul_le_mul_of_nonpos_right (hm.monotoneOn hs.le ht.le h)
        (mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr (he.ge.trans
          (hc.phi_decreasing hs.le ht.le h))))
    exact mul_le_mul_of_nonneg_right (hm.monotoneOn ht.le hs.le h)
      (mul_nonneg_of_nonpos_of_nonpos hh (sub_nonpos.mpr
        ((hc.phi_decreasing ht.le hs.le h).trans he.le)))
  have hi := hc.moment_int.1
  have hf := hc.moment_flux
  have hx := integral_mono_ae ((hi.const_mul (c.logSlope t)).integrableOn (s:=Ioi 0))
    hf.1.neg.integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi hle)
  rw [integral_const_mul,integral_neg',hf.2,neg_zero] at hx
  rw [Rank.even_integral hi (fun s => by simp [momentDiff,hc.phi_even])]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (nonpos_of_mul_nonpos_right hx hp)

theorem fourth_bound : (∫ s, c.φ s^4) ≤ 9*c.q₀^2/8 := by
  have h := hc.moment_nonpos
  rw [hc.moment_int.2] at h
  nlinarith only [h,sq_nonneg (2*c.φ 0-3*c.q₀)]

end Lines
end Tangential.Cells

