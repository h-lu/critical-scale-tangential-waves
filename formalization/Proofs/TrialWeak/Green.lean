module
public import Proofs.TrialWeak.Edge

/-! Green's identity on the square for arbitrary weak first derivatives. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect

variable {f g : Field}

lemma trim_lim (hf : Wall.L sqr f) (hg : Continuous g) :
    Tendsto (fun n => M (trim (rate n) g) f) atTop (𝓝 (M g f)) := by
  have hi : Integrable (fun p => g p * f p) (Wall.μ sqr) :=
    (square_l2 hg).integrable_mul hf
  refine tendsto_integral_of_dominated_convergence (fun p => |g p * f p|) ?_ hi.abs ?_ ?_
  · intro n
    exact (hg.mul (((cut_smooth _).continuous.comp continuous_fst).mul
      ((cut_smooth _).continuous.comp continuous_snd))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · intro n
    filter_upwards with p
    change ‖g p * (cut (rate n) p.1 * cut (rate n) p.2) * f p‖ ≤ _
    rw [Real.norm_eq_abs,mul_right_comm,abs_mul,abs_mul (cut ..)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (cut_bound ..)).trans (cut_bound ..))
  filter_upwards [inside] with p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cut_one hp.1,cut_one hp.2] with n hx hy
  simp only [trim,Pi.mul_apply,tensor,hx.1,hy.1,mul_one]

lemma flux_lim (hf : Wall.L sqr f) (i : Idx) :
    Tendsto (fun n => M (dx (e i) * tensor (deriv (cut (rate n))) (cut (rate n))) f)
      atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := flux_bound i
  rw [show (0:ℝ) = ∫ _p in sqr, (0:ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun p => B * |f p|) ?_
    ((square_l1 hf).abs.const_mul B) ?_ ?_
  · intro n
    exact ((diff_dx (smooth i)).continuous.mul
      ((((cut_smooth _).continuous_deriv (by simp)).comp continuous_fst).mul
        ((cut_smooth _).continuous.comp continuous_snd))).aestronglyMeasurable.mul
          hf.aestronglyMeasurable
  · intro n
    filter_upwards [inside] with p hp
    simp only [Real.norm_eq_abs,Pi.mul_apply,tensor,← mul_assoc]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB n p hp) (abs_nonneg _)
  filter_upwards [inside] with p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cut_one hp.1] with n hx
  simp only [Pi.mul_apply,tensor,hx.2,zero_mul,mul_zero]

lemma green_horizontal (hf : Wall.L sqr f) (hg : Wall.L sqr g)
    (hp : ∀ φ : Field, ContDiff ℝ ∞ φ → ∀ n,
      M (trim (rate n) φ) g = -M (dx (trim (rate n) φ)) f) (i : Idx) :
    M (dx (e i)) g = (i.1:ℝ)^2*π^2*M (e i) f := by
  have hd := contDiff_dx (m:=∞) (e_smooth i) (by simp)
  have hl := ((trim_lim hf (contDiff_dx (m:=0) hd (by simp)).continuous).add (flux_lim hf i)).neg
  rw [add_zero,e_xx,M_smul,neg_mul,neg_neg] at hl
  refine tendsto_nhds_unique (trim_lim hg hd.continuous) (hl.congr (fun n => ?_))
  have h₁ := (trimmed (rate_pos n) (contDiff_dx (m:=∞) hd (by simp))).1.continuous
  have h₂ : Continuous (dx (e i) * tensor (deriv (cut (rate n))) (cut (rate n))) :=
    hd.continuous.mul ((((cut_smooth _).continuous_deriv (by simp)).comp continuous_fst).mul
      ((cut_smooth _).continuous.comp continuous_snd))
  rw [hp _ hd n,trim_x hd]
  unfold M J
  rw [add_mul,integral_add' ((square_l2 h₁).integrable_mul hf)
    ((square_l2 h₂).integrable_mul hf),e_xx]

structure Form (v : Jet) : Prop where
  square : SquareJet sqr v
  parts : ∀ φ : Field, testOn box φ →
    M φ v.2.1 = -M (dx φ) v.1 ∧ M φ v.2.2 = -M (dy φ) v.1

lemma swap_l2 (hf : Wall.L sqr f) : Wall.L sqr (swapField f) := by
  have h : MeasurePreserving (Prod.swap : Pt → Pt) (Wall.μ sqr) (Wall.μ sqr) := by
    change MeasurePreserving _ ((volume.prod volume).restrict (seg ×ˢ seg))
      ((volume.prod volume).restrict (seg ×ˢ seg))
    rw [← Measure.prod_restrict]
    exact Measure.measurePreserving_swap
  exact hf.comp_measurePreserving h

lemma Form.green {v : Jet} (h : Form v) (i : Idx) (k : ℝ) :
    M (dx (e i)) v.2.1 / 81 + (k/π)^2 * M (dy (e i)) v.2.2 = val k i * M (e i) v.1 := by
  have hx := green_horizontal h.square.1 h.square.2.1
    (fun _ hf n => (h.parts _ (trimmed (rate_pos n) hf)).1) i
  have hh (φ : Field) (n : ℕ) :
      trim (rate n) (swapField φ) = swapField (trim (rate n) φ) := by
    ext p
    simp [trim,swapField,tensor,mul_comm]
  have hy := green_horizontal (swap_l2 h.square.1) (swap_l2 h.square.2.2)
    (fun φ hφ n => by
      have ha : ContDiff ℝ ∞ (swapField φ) := hφ.comp (contDiff_snd.prodMk contDiff_fst)
      have ht := (h.parts _ (trimmed (rate_pos n) ha)).2
      rw [hh,dy_swap] at ht
      rw [M,M,← swap_J,← swap_J (dx _ * _)]
      exact ht) i.swap
  rw [← swap_e,dx_swap,M,M,show (i.swap.1:ℝ) = i.2 by rfl] at hy
  change J (swapField (dy (e i) * v.2.2)) = _ * J (swapField (e i * v.1)) at hy
  rw [swap_J,swap_J] at hy
  change M (dy (e i)) v.2.2 = (i.2:ℝ)^2*π^2 * M (e i) v.1 at hy
  rw [hx,hy,val]
  field_simp

end Tangential.TrialWeak
