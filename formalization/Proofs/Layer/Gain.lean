module
public import Proofs.Decay.Bounded

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f V : Field} {p : Pt} {H M : ℝ}

lemma in_unit_square {x : Pt} (h : rad2 p x ≤ 1) : x ∈ square p 1 := by
  have h₁ : (x.1-p.1)^2 ≤ 1 := (le_add_of_nonneg_right (sq_nonneg (x.2-p.2))).trans h
  have h₂ : (x.2-p.2)^2 ≤ 1 := (le_add_of_nonneg_left (sq_nonneg (x.1-p.1))).trans h
  exact ⟨le_of_sq_le_sq (by rw [sq_abs,one_pow];exact h₁) zero_le_one,
    le_of_sq_le_sq (by rw [sq_abs,one_pow];exact h₂) zero_le_one⟩

lemma gain_upper (hh : 0 < H) (hm : 0 < M) (hf : ContDiff ℝ 2 f)
    (hb : Uniform (square p 1) f (M*H)) (hv : ∀ x ∈ square p 1, H ≤ V x)
    (he : ∀ x ∈ square p 1, -(M*H) ≤ lap f x - V x * f x) : f p ≤ 6*M := by
  by_contra! ht
  let u := f - (M*H) • rad2 p
  have hq : ContDiff ℝ 2 ((M*H) • rad2 p) :=
    ((smooth_rad2 p).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).const_smul (M*H)
  have hu : ContDiff ℝ 2 u := hf.sub hq
  obtain ⟨z,hz,hmax⟩ := (compact_rad2 p 1).exists_isMaxOn
    ⟨p,by simp⟩ hu.continuous.continuousOn
  have h₀ : 6*M < u z := (show 6*M < u p by simpa [u] using ht).trans_le
    (hmax (show rad2 p p ≤ 1 by simp))
  change rad2 p z ≤ 1 at hz
  have hs := in_unit_square hz
  have hl : rad2 p z < 1 := by
    refine hz.lt_of_ne fun h => ?_
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h,mul_one] at h₀
    linarith only [h₀,(abs_le.mp (hb z hs)).2,hm]
  have hx : IsLocalMax u z :=
    hmax.isLocalMax ((smooth_rad2 p).continuous.continuousAt.eventually (ge_mem_nhds hl))
  have hd := lap_nonpos hu.continuous.continuousAt hx
  unfold u at hd
  rw [lap_sub hf.contDiffAt hq.contDiffAt,lap_smul,Pi.smul_apply,
    smul_eq_mul,lap_rad2] at hd
  have h₁ : 6*M < f z :=
    h₀.trans_le (sub_le_self _ (mul_nonneg (mul_pos hm hh).le (rad2_nonneg _ _)))
  have h₂ := mul_le_mul_of_nonneg_right (hv _ hs) ((by positivity : 0 < 6*M).trans h₁).le
  linarith only [hd,h₂,mul_lt_mul_of_pos_left h₁ hh,he _ hs,mul_pos hm hh]

theorem gain (hh : 0 < H) (hm : 0 < M) (hf : ContDiff ℝ 2 f)
    (hb : Uniform (square p 1) f (M*H)) (hv : ∀ x ∈ square p 1, H ≤ V x)
    (he : ∀ x ∈ square p 1, |lap f x - V x * f x| ≤ M*H) : |f p| ≤ 6*M := by
  refine abs_le.mpr ⟨neg_le.mp ?_,gain_upper hh hm hf hb hv (fun x hx => (abs_le.mp (he x hx)).1)⟩
  apply gain_upper hh hm hf.neg (fun x hx => by simpa using hb x hx) hv
  intro x hx
  erw [lap_neg,Pi.neg_apply]
  linarith only [(abs_le.mp (he x hx)).2]

end Tangential.Wall.Layer
