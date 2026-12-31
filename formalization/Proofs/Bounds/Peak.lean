module
public import Proofs.Bounds.Integral
public import Proofs.Bounds.Period

/-! Large peaks of a bounded positive deficit occupy a square of area
bounded below by a fixed multiple of the reciprocal height. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

namespace Box
variable {L δ r M : ℝ} {V : Line} {f : Field}

lemma increment {g p : Line} (hg : ∀ x, HasDerivAt g (p x) x)
    (hp : ∀ x ∈ seg 1, |p x| ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    |g x - g 0| ≤ |x| * L := by
  obtain ⟨c,hc,he⟩ := mv_step (a := 0) (b := 1)
    (u := fun t => g (t*x)) (v := fun t => p (t*x)*x) (fun t _ => by
      have h := (hg (t*x)).comp t ((hasDerivAt_id' t).mul_const x)
      rw [one_mul] at h
      exact h) (by norm_num)
  simp only [one_mul,zero_mul,sub_zero] at he
  have hx' : c*x ∈ seg 1 := by
    rw [mem_seg,abs_mul,abs_of_pos hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2.le).trans hx
  rw [he,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hp _ hx') (abs_nonneg _)

lemma lower {K : ℝ} (hf : ContDiff ℝ 2 f) (hK : 0 ≤ K) (h0 : 1/2 ≤ f (0,0))
    (hu : Uniform univ f 1) (hl : Uniform (rect 2) (lap f) K)
    (hd : δ ≤ 1/2) (hd' : δ*(2*1+K+1) ≤ 1/8) :
    ∀ x ∈ rect δ, 1/4 ≤ f x := by
  have hgrad (x : Pt) (hx : x ∈ rect 1) :
      |dx f x| ≤ 2*1+K+1 ∧ |dy f x| ≤ 2*1+K+1 := by
    have hb : Uniform (square x 1) (lap f) K := by
      intro y hy
      have hh {a b : ℝ} (h : |a-b| ≤ 1) (hb : b ∈ seg 1) : a ∈ seg 2 := by
        constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,hb.1,hb.2]
      exact hl y ⟨hh hy.1 hx.1,hh hy.2 hx.2⟩
    have ht : Uniform (square x 1) f 1 := fun y _ => hu y trivial
    exact ⟨local_dx_bound hf zero_le_one hK ht hb,local_dy_bound hf zero_le_one hK ht hb⟩
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have hs' : |s| ≤ δ := mem_seg.mp hs
  have ht' : |t| ≤ δ := mem_seg.mp ht
  have hs1 : |s| ≤ 1 := by linarith
  have ht1 : |t| ≤ 1 := by linarith
  have hdif := hf.differentiable (by decide)
  have h1 := increment (g := fun x => f (x,t)) (p := fun x => dx f (x,t))
    (fun x => slice_x hdif (x,t)) (fun x hx => (hgrad _ ⟨hx,mem_seg.mpr ht1⟩).1) hs1
  have h2 := increment (g := fun x => f (0,x)) (p := fun x => dy f (0,x))
    (fun x => slice_y hdif (0,x)) (fun x hx => (hgrad _ ⟨mem_seg.mpr
      (show |(0:ℝ)| ≤ 1 by norm_num),hx⟩).2) ht1
  have hpos : 0 ≤ 2*1+K+1 := by positivity
  linarith [(abs_le.mp h1).1,(abs_le.mp h2).1,
    mul_le_mul_of_nonneg_right hs' hpos,mul_le_mul_of_nonneg_right ht' hpos]

lemma lap_bound (hV : IsUpper V) (hf : PositiveCell V f)
    (hM : 1 ≤ M) (hb : ∀ x, f x ≤ M) (hr : 0 < r) (hr' : r^2*M = 1) :
    Uniform (rect 2) (lap (M⁻¹ • dilate f r)) (2*V 2+1) := by
  intro x hx
  let y := (r*x.1,r*x.2)
  have hm : 0 < M := by linarith
  have hrr : r^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg r)]
  have hrr' : r ≤ 1 := by nlinarith
  have h1 : V y.1 ≤ V 2 := hV.bound (by
    change |r*x.1| ≤ 2
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hrr').trans (mem_seg.mp hx.1))
  have h2 : |2*V y.1-f y| ≤ 2*V 2+M := abs_le.mpr (by
    constructor <;> linarith [hb y,hV.pos y.1,hV.pos 2,hf.2.2 y])
  have h3 : r^2*|2*V y.1-f y| ≤ 2*V 2+1 := by
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_le_mul_of_nonneg_right hrr (hV.pos 2).le]
  have h4 : |M⁻¹*f y| ≤ 1 := by
    rw [abs_of_pos (mul_pos (inv_pos.mpr hm) (hf.2.2 y)),inv_mul_le_iff₀ hm,mul_one]
    exact hb y
  rw [lap_smul,lap_dilate hf.1.1,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change |M⁻¹ * (r^2 * lap f y)| ≤ _
  rw [show M⁻¹ * (r^2 * lap f y) = r^2*(2*V y.1-f y)*(M⁻¹*f y) by
    rw [show lap f y = 2*V y.1*f y - f y^2 by linarith [hf.1.2 y]]
    ring, abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_right (by positivity) h4).trans h3

lemma peak (hV : IsUpper V) (hf : PositiveCell V f)
    (hM : 1 ≤ M) (hb : ∀ x, f x ≤ M) (hr : 0 < r) (hr' : r^2*M = 1)
    (h0 : M/2 ≤ f (0,0)) (hd : δ ≤ 1/2) (hd' : δ*(2*1+(2*V 2+1)+1) ≤ 1/8) :
    ∀ x ∈ rect (r*δ), M/4 ≤ f x := by
  have hm : 0 < M := by linarith
  have hp := hV.pos 2
  have hs : ContDiff ℝ 2 (M⁻¹ • dilate f r) := (smooth_dilate hf.1.1 r).const_smul (M⁻¹)
  have h1 : 1/2 ≤ (M⁻¹ • dilate f r) (0,0) := by
    simp only [Pi.smul_apply,smul_eq_mul,dilate,mul_zero,le_inv_mul_iff₀ hm]
    linarith
  have h2 : Uniform univ (M⁻¹ • dilate f r) 1 := by
    intro y _
    rw [Pi.smul_apply,smul_eq_mul,dilate,abs_of_pos (mul_pos (inv_pos.mpr hm) (hf.2.2 _)),
      inv_mul_le_iff₀ hm,mul_one]
    exact hb _
  have hl := lower hs (by positivity : 0 ≤ 2*V 2+1) h1 h2
    (lap_bound hV hf hM hb hr hr') hd hd'
  rintro ⟨s,t⟩ hx
  have hseg {a : ℝ} (ha : a ∈ seg (r*δ)) : a/r ∈ seg δ := by
    rw [mem_seg,abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm δ]
    exact mem_seg.mp ha
  have hh := hl (s/r,t/r) ⟨hseg hx.1,hseg hx.2⟩
  simp only [Pi.smul_apply,smul_eq_mul,dilate,mul_div_cancel₀ _ hr.ne',le_inv_mul_iff₀ hm] at hh
  linarith

end Box
end Tangential

