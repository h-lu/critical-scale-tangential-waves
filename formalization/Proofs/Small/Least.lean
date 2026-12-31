module
public import Proofs.Small.Recombine

/-! Elementary least-period test from the uniform approximation of
the odd harmonics by the pure cosine. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart Real Set
variable {c : Cells} (b : Frame c tau) {t : ℝ}

lemma period_test {f : Field} (hf : Period f tau)
    (h : ∀ a, π/2 ≤ a → a ≤ π+π/2 → ¬Period f a) : Least f tau := by
  have aux (a : ℝ) (ha : 0 < a) (hb : a ≤ π) (hp : Period f a) : False := by
    let n := ⌈(π/2)/a⌉₊
    have h₁ : π/2 ≤ (n:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have h₂ : (n:ℝ)*a < π/2 + a :=
      (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
        (show 0 ≤ (π/2)/a by positivity)) ha).trans_eq
        (by rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul])
    have he := hp.smul_int n
    rw [zsmul_eq_mul,Int.cast_natCast] at he
    exact h _ h₁ (by linarith only [h₂,hb]) he
  refine ⟨tau_pos,hf,fun a ha hp => le_of_not_gt fun he => ?_⟩
  rcases le_total a π with h₀|h₀
  · exact aux a ha h₀ hp
  exact aux (tau-a) (sub_pos.mpr he) (by unfold tau; linarith only [h₀]) (hf.sub hp)

lemma least (ht : t ∈ seg) (hp : 0 < t) : Least (angular b t) tau := by
  apply period_test (f:=angular b t) (b.period _)
  intro a h₁ h₂ ha
  have hn : chart.w true 0 (0,a) ≤ 0 := by
    rw [G_first]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [G_positive] : 0 ≤ chart.w true 0 (0,0))
      (cos_nonpos_of_pi_div_two_le_of_le h₁ h₂)
  have hh := (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 2/100)).mp
    (close_odd b ht) (0,a)
  have he : b.B (G b) (0,a) = chart.w true 0 (0,a) := verifiedY.point b 0 _
  rw [Real.norm_eq_abs,sub_apply,he] at hh
  have h₀ := congrFun ha (0,0)
  have hπ := congrFun (ha.shift π) (0,0)
  rw [angular_shift b ht] at hπ
  rw [angular_eq] at h₀
  simp only [shift,zero_add,Pi.sub_apply,Pi.smul_apply,add_apply,_root_.smul_apply,smul_eq_mul]
    at h₀ hπ
  have hd := mul_lt_mul_of_pos_left (show b.B (oddPart b t) (0,a) < b.B (oddPart b t) (0,0) by
    linarith only [(abs_le.mp hh).2,hn,positive_odd b ht]) (sqrt_pos.mpr hp)
  linarith only [hd,h₀,hπ]

lemma cell (ht : t ∈ seg) (hp : 0 < t) : PositiveCell c.upper (field b t) := by
  apply b.physical_positive (k_pos b ht) (mul_div_cancel₀ tau (k_pos b ht).ne') (equation b ht)
  intro h
  have hh := angular_order b ht hp
  change (b.B (waveVec b t) : Field) (0,π) < (b.B (waveVec b t):Field) (0,0) at hh
  rw [h] at hh
  exact lt_irrefl _ hh

lemma least_field (ht : t ∈ seg) (hp : 0 < t) : Least (field b t) (tau/k b t) := by
  have hk := k_pos b ht
  have hl := least b ht hp
  refine ⟨div_pos tau_pos hk,hl.2.1.stretch (mul_div_cancel₀ _ hk.ne'),fun a ha h => ?_⟩
  have he := h.stretch (inv_mul_cancel_left₀ hk.ne' a)
  rw [field,stretch_inv hk] at he
  rw [div_le_iff₀ hk,mul_comm]
  exact hl.2.2 _ (mul_pos hk ha) he

lemma even_field (ht : t ∈ seg) : EvenZ (field b t) := by
  have ha : Grade 1 (b.B (evenPart b t)) := even_mem b ht
  have hb : Grade (-1) (b.B (oddPart b t)) := odd_mem b ht
  intro x z
  simp only [field,stretch_apply,mul_neg,angular_eq,add_apply,_root_.smul_apply,
    ha.axial x (k b t*z),hb.axial x (k b t*z)]

lemma half_angle (ht : t ∈ seg) : k b t*(tau/k b t/2) = π := by
  rw [← mul_div_assoc,mul_div_cancel₀ _ (k_pos b ht).ne',tau]
  ring

lemma wave (ht : t ∈ seg) (hp : 0 < t) : Wave c.upper (field b t) (tau/k b t) := by
  have hw := cell b ht hp
  have hl := least_field b ht hp
  have he := even_field b ht
  apply Cycle.wave _ b.lines
  refine ⟨hw,hl,he,lt_of_not_ge ?_⟩
  intro h
  have hv : Valley c (field b t) (tau/k b t) := by
    refine ⟨⟨hw,hl,he⟩,lt_of_le_of_ne h (fun hh => ?_)⟩
    have hh' := half_pos hl.1
    exact hh'.ne (hl.signal_inj b.lines hw he ⟨le_rfl,hh'.le⟩ ⟨hh'.le,le_rfl⟩ hh)
  have hq := (hv.cycle b.lines).wave b.lines
  have hm := hq.peak 0 (tau/k b t/2) ⟨half_pos hl.1,half_lt_self hl.1⟩
  change shift (field b t) _ _ < shift (field b t) _ _ at hm
  simp only [shift,zero_add,add_halves] at hm
  have hp' : field b t (0,tau/k b t) = field b t (0,0) := by
    simpa only [shift,zero_add] using congrFun hl.2.1 (0,0)
  rw [hp',field,stretch_apply,stretch_apply,mul_zero,half_angle b ht] at hm
  exact (angular_order b ht hp).asymm hm

end Tangential.Small
