module
public import Proofs.Traces.Boundary

/-! Basic calculus of finite cosine series on the normalized rectangle.
The second derivative fields contain the squared integer frequencies. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real Finset

structure Modes (f X Y : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  normal : Data.Even f
  axial : EvenZ f
  per : Period f tau
  xx : dx (dx f) = (-π^2) • X
  yy : dy (dy f) = -Y
  axis : ∀ p : Pt, |p.1| = 1 → dx f p = 0

namespace Modes
variable {f X Y g A B : Field}

lemma zero : Modes 0 0 0 := by
  refine ⟨contDiff_const,fun _ _ => rfl,fun _ _ => rfl,rfl,?_,?_,?_⟩ <;> simp

lemma add (h : Modes f X Y) (k : Modes g A B) : Modes (f+g) (X+A) (Y+B) := by
  have hf := h.smooth.differentiable (by decide)
  have hg := k.smooth.differentiable (by decide)
  refine ⟨h.smooth.add k.smooth,fun x y => ?_,fun x y => ?_,congrArg₂ (· + ·) h.per k.per,
    ?_,?_,fun p hp => ?_⟩
  · rw [Pi.add_apply,Pi.add_apply,h.normal,k.normal]
  · rw [Pi.add_apply,Pi.add_apply,h.axial,k.axial]
  · rw [dx_add hf hg,dx_add (diff_dx h.smooth) (diff_dx k.smooth),h.xx,k.xx,smul_add]
  · rw [dy_add hf hg,dy_add (diff_dy h.smooth) (diff_dy k.smooth),h.yy,k.yy,neg_add]
  rw [dx_add hf hg,Pi.add_apply,h.axis p hp,k.axis p hp,add_zero]

lemma smul (h : Modes f X Y) (a : ℝ) : Modes (a • f) (a • X) (a • Y) := by
  refine ⟨h.smooth.const_smul a,fun x y => ?_,fun x y => ?_,congrArg (a • ·) h.per,
    ?_,?_,fun p hp => ?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,h.normal]
  · rw [Pi.smul_apply,Pi.smul_apply,h.axial]
  · rw [dx_smul,dx_smul,h.xx,smul_comm]
  · rw [dy_smul,dy_smul,h.yy,smul_neg]
  rw [dx_smul,Pi.smul_apply,h.axis p hp,smul_zero]

lemma polyModes {F G H : ℕ → Field} (h : ∀ i, Modes (F i) (G i) (H i)) (t : ℝ) (n : ℕ) :
    Modes (fun x => poly n (fun i => F i x) t) (fun x => poly n (fun i => G i x) t)
      (fun x => poly n (fun i => H i x) t) := by
  induction n with
  | zero => simpa [poly,Pi.zero_def] using zero
  | succ n ih =>
    simp only [poly,sum_range_succ]
    exact ih.add ((h n).smul (t^n))

end Modes

lemma line_even (a : ℕ → ℤ) (i m w : ℕ) (u : ℝ) : line a i m w (-u) = line a i m w u := by
  induction m generalizing i w <;> simp [line, *]

lemma sine_odd (i m w : ℕ) (u : ℝ) : sine i m w (-u) = -sine i m w u := by
  induction m generalizing i w with
  | zero => simp [sine]
  | succ m ih => rw [sine,sine,ih,mul_neg,sin_neg]; ring

lemma line_angle (j i m w : ℕ) (u : ℝ) :
    line (angle j) i m w u = (j:ℝ)^2*line (unit 0) i m w u := by
  induction m generalizing i w with
  | zero => simp [line]
  | succ m ih =>
    rw [line,line,ih]
    simp [angle,unit]
    ring

def block (m j w : ℕ) (a : ℕ → ℕ → ℤ) : Field :=
  fun p => 4 * line (a j) 0 m w (π*p.1) * cos (j*p.2)

lemma block_dx (m j w : ℕ) : dx (block m j w unit) =
    fun p => 4 * (sine 0 m w (π*p.1)*π) * cos (j*p.2) := by
  ext p
  have h := (((line_D 0 m w (π*p.1)).comp p.1 ((hasDerivAt_id' p.1).const_mul π)).const_mul
    4).mul_const (cos (j*p.2))
  rw [mul_one] at h
  exact h.deriv

lemma block_dy (m j w : ℕ) : dy (block m j w unit) =
    fun p => 4 * line (unit 0) 0 m w (π*p.1) * (-sin (j*p.2) * j) := by
  ext p
  have h := ((hasDerivAt_id' p.2).const_mul (j:ℝ)).cos.const_mul
    (4 * line (unit 0) 0 m w (π*p.1))
  rw [mul_one] at h
  exact h.deriv

lemma block_modes (m j w : ℕ) :
    Modes (block m j w unit) (block m j w normal) (block m j w angle) := by
  refine ⟨?_,fun x y => ?_,fun x y => ?_,?_,?_,?_,fun p hp => ?_⟩
  · have h : ContDiff ℝ 2 (line (unit j) 0 m w) :=
      (line_smooth (unit j) 0 m w).of_le (by simp)
    unfold block
    fun_prop
  · simp only [block,mul_neg,line_even]
  · simp only [block,mul_neg,cos_neg]
  · ext p
    simp only [block,shift,mul_add,tau,cos_add_nat_mul_two_pi]
  · ext p
    rw [block_dx]
    have h := ((((sine_D 0 m w (π*p.1)).comp p.1
      ((hasDerivAt_id' p.1).const_mul π)).mul_const π).const_mul 4).mul_const (cos (j*p.2))
    refine h.deriv.trans ?_
    simp only [block,Pi.smul_apply,smul_eq_mul,show normal j = normal 0 from rfl]
    ring
  · ext p
    rw [block_dy]
    have h := ((((hasDerivAt_id' p.2).const_mul (j:ℝ)).sin.neg).mul_const (j:ℝ)).const_mul
      (4 * line (unit 0) 0 m w (π*p.1))
    refine h.deriv.trans ?_
    simp only [Pi.neg_apply,block,line_angle]
    ring
  rw [block_dx]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hp with he|he <;>
    simp [he,sine_odd,sine_edge]

end Tangential.Certificate
