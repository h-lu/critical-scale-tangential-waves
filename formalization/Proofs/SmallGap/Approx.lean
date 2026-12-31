module
public import Proofs.SmallGap.Basis

/-! Each low harmonic can be approximated by a bounded multiple of the tangential derivative of the first harmonic. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap

variable {c : Cells} {r : ℝ}

def mult (c : Cells) (j : ℤ) (r : ℝ) : Line := fun z =>
  Angle.q c.LStar j z * deriv (Angle.q c.LStar 1) z / (r + deriv (Angle.q c.LStar 1) z ^ 2)

lemma mult_test (hc : c.Lines) (j : ℤ) (hr : 0 < r) :
    Continuous (mult c j r) ∧ Function.Periodic (mult c j r) c.LStar := by
  have h1 := (Angle.test hc.LStar_pos 1).der
  have hj := Angle.test hc.LStar_pos j
  refine ⟨(hj.1.continuous.mul h1.1.continuous).div
    (continuous_const.add (h1.1.continuous.pow 2)) (fun z => ?_),fun z => ?_⟩
  · exact (add_pos_of_pos_of_nonneg hr (sq_nonneg _)).ne'
  · simp only [mult,h1.2 z,hj.2 z]

lemma tone_nonzero (hc : c.Lines) :
    ∀ᵐ p : Pt, deriv (Angle.q c.LStar 1) p.2 ≠ 0 := by
  have h : ∀ᵐ p : Pt, ∀ n : ℤ, p.2 ≠ n * π / c.kStar :=
    ae_all_iff.mpr fun n => Ends.ae_snd_ne _
  filter_upwards [h] with p hp
  have hs : Angle.s c.LStar 1 p.2 ≠ 0 := by
    rw [Angle.s,hc.freq_one]
    intro he
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp he
    exact hp n ((eq_div_iff hc.kStar_pos.ne').mpr ((mul_comm _ _).trans hn.symm))
  have hf : Angle.freq c.LStar 1 ≠ 0 := hc.freq_one ▸ hc.kStar_pos.ne'
  change deriv (fun z => Angle.c c.LStar 1 z / Angle.scale c.LStar 1) p.2 ≠ 0
  rw [((Angle.c_der (T:=c.LStar) 1 p.2).div_const (Angle.scale c.LStar 1)).deriv]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hf) (Angle.positive hc.LStar_pos 1).ne'

def err (c : Cells) (j : ℤ) (r : ℝ) : Field :=
  c.harmonic j - transverse (mult c j r) * dy (c.harmonic 1)

lemma err_eq (c : Cells) (j : ℤ) (hr : 0 < r) (p : Pt) :
    err c j r p = c.harmonic j p * (r / (r + deriv (Angle.q c.LStar 1) p.2 ^ 2)) := by
  simp only [err,Cells.harmonic,Pi.sub_apply,Pi.mul_apply,dy_tensor,tensor,transverse,mult]
  field_simp
  ring

lemma err_limit (hc : c.Lines) (j : ℤ) :
    Tendsto (fun r => massNorm (some c.LStar) (err c j r)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r => sqMass (region (some c.LStar)) (err c j r)) (𝓝[>] 0) (𝓝 0) := by
    unfold sqMass
    conv_rhs => rw [show (0:ℝ) = ∫ _ in region (some c.LStar), (0:ℝ) by simp]
    apply tendsto_integral_filter_of_dominated_convergence (fun p => c.harmonic j p ^ 2)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hd := (hc.harmonic_core 1).second.l2
      have hm := mult_test hc j hr
      obtain ⟨C,hC⟩ := periodic_bound hc.LStar_pos hm.1 hm.2
      have hl := (massNorm_mul hd (g:=transverse (mult c j r))
        (hm.1.comp continuous_snd) (fun p => hC p.2)).1
      exact ((hc.harmonic_mode j).l2.sub hl).integrable_sq.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),err_eq c j hr]
      apply sq_le_sq.mpr
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      change 0 < r at hr
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    · exact (hc.harmonic_mode j).l2.integrable_sq
    · filter_upwards [ae_restrict_of_ae (tone_nonzero hc)] with p hp
      have h0 := (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left h0
      have hx := (ht.div (ht.add_const (deriv (Angle.q c.LStar 1) p.2 ^ 2))
        (by rw [zero_add]; exact pow_ne_zero _ hp)).const_mul (c.harmonic j p)
      simp only [zero_div,mul_zero] at hx
      refine (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using hx.pow 2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [err_eq c j hr]
  have ht := h.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht

end Tangential.SmallGap

