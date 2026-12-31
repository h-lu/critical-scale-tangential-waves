module
public import Proofs.Rectangle.High

/-! Completion of the square against the omitted modes. The projection
of C u onto the retained modes does not couple to the tail. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Set Finset
variable {ι : Type} {r : ι → Idx} {s : Finset ι} {f U p q : Field} {k z : ℝ}

def Q (k z : ℝ) (U f : Field) := K k f f + M (U*f) f - z*M f f
def floor (z : ℝ) (U : Field) := ∀ x ∈ sqr, 9+z-81/4 ≤ U x

def reduced (s : Finset ι) (r : ι → Idx) (k z : ℝ) (U p : Field) :=
  Q k z U p - (M (U*p) (U*p) - M (proj s r (U*p)) (proj s r (U*p)))/9

lemma high_Q (hf : ContDiff ℝ 2 f) (hr : InjOn r s)
    (hs : ∀ i, val k i < 81/4 → ∃ j ∈ s, r j = i) (hu : Continuous U) (hz : floor z U) :
    9 * M (f-proj s r f) (f-proj s r f) ≤ Q k z U (f-proj s r f) := by
  let v := f-proj s r f
  have hv : Continuous v := hf.continuous.sub (proj_smooth ..).continuous
  have h : (9+z-81/4)*M v v ≤ M (U*v) v := by
    rw [M,M,← J_smul]
    refine J_le ((hv.mul hv).const_smul (9+z-81/4)) ((hu.mul hv).mul hv) fun x hx => ?_
    simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz x hx) (mul_self_nonneg _)
  unfold Q
  dsimp only [v] at h
  linarith only [h,tail_high hf hr hs]

lemma pot_sq (hu : Continuous U) (hp : Continuous p) (hq : Continuous q) :
    M (U*(p+q)) (p+q) = M (U*p) p + 2*M (U*p) q + M (U*q) q := by
  rw [mul_add,M_add (hu.mul hp) (hu.mul hq) (hp.add hq),
    M_sym (U*p),M_sym (U*q),M_add hp hq (hu.mul hp),M_add hp hq (hu.mul hq),
    M_sym p (U*p),M_sym q (U*p),M_sym q (U*q),← M_mul U p q]
  ring

lemma Q_split (hr : InjOn r s) (hf : ContDiff ℝ 2 f) (hu : Continuous U) (k z : ℝ) :
    Q k z U f = Q k z U (proj s r f) + 2*M (U*proj s r f) (f-proj s r f) +
      Q k z U (f-proj s r f) := by
  have he := pot_sq hu (proj_smooth s r f).continuous (hf.continuous.sub
    (proj_smooth s r f).continuous)
  rw [add_sub_cancel] at he
  unfold Q
  rw [K_split hr hf,M_split hr hf.continuous,he]
  ring

lemma square (hp : Continuous p) (hq : Continuous q) :
    0 ≤ M p p/9 + 2*M p q + 9*M q q := by
  have hh := M_pos (p+(9:ℝ) • q)
  rw [M_sq hp (g:=(9:ℝ) • q) (hq.const_smul 9),M_sym p ((9:ℝ) • q),
    M_smul,M_smul,M_sym q ((9:ℝ) • q),M_smul,M_sym q p] at hh
  linarith only [hh]

lemma coupling (hr : InjOn r s) (hf : Continuous f) (hp : Continuous p) :
    0 ≤ (M p p-M (proj s r p) (proj s r p))/9 +
      2*M p (f-proj s r f) + 9*M (f-proj s r f) (f-proj s r f) := by
  have hc := hf.sub (proj_smooth s r f).continuous
  have hh := square (hp.sub (proj_smooth s r p).continuous) hc
  have ht : M (proj s r p) (f-proj s r f) = 0 := M_perp hr hf _
  rw [M_sub hp (proj_smooth ..).continuous hc,ht] at hh
  linarith only [hh,M_split hr hp]

theorem schur (hf : ContDiff ℝ 2 f) (hr : InjOn r s)
    (hs : ∀ i, val k i < 81/4 → ∃ j ∈ s, r j = i) (hu : Continuous U) (hz : floor z U) :
    reduced s r k z U (proj s r f) ≤ Q k z U f := by
  rw [Q_split hr hf hu,reduced]
  linarith only [coupling hr hf.continuous (hu.mul (proj_smooth s r f).continuous),
    high_Q hf hr hs hu hz]

end Tangential.Rect
