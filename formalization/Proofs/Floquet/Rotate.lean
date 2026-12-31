module
public import Proofs.Floquet.Phase

/-! Real coordinate calculus for the unitary gauge. The second
coordinate is obtained from the first by a fixed quarter turn. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Galerkin Real
open scoped ContDiff
variable {c : Cells} {T k a : ℝ} {f g W : Field}

lemma dx_C (k : ℝ) : dx (C k) = 0 := dx_transverse (fun z => cos (k*z))
lemma dx_S (k : ℝ) : dx (S k) = 0 := dx_transverse (fun z => sin (k*z))
lemma dy_C (k : ℝ) : dy (C k) = (-k) • S k := by
  ext p
  have hh := ((hasDerivAt_id' p.2).const_mul k).cos.deriv
  exact hh.trans (by simp [S]; ring)
lemma dy_S (k : ℝ) : dy (S k) = k • C k := by
  ext p
  have hh := ((hasDerivAt_id' p.2).const_mul k).sin.deriv
  exact hh.trans (by simp [C,mul_comm])
lemma lap_C (k : ℝ) : lap (C k) = (-(k^2)) • C k := by
  rw [lap,dx_C,dx_zero,zero_add,dy_C,dy_smul,dy_S,smul_smul,neg_mul,sq]
lemma lap_S (k : ℝ) : lap (S k) = (-(k^2)) • S k := by
  rw [lap,dx_S,dx_zero,zero_add,dy_S,dy_smul,dy_C,smul_smul,mul_neg,sq]

lemma rot_reg {n : ℕ∞ω} (hn : n ≤ ∞) (k : ℝ) (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (rot k f g) :=
  (((C_reg k).of_le hn).mul hf).sub (((S_reg k).of_le hn).mul hg)

def coordOp (c : Cells) (W : Field) (k a : ℝ) (f g : Field) :=
  A c.upper f - (2:ℝ) • (W*f) + (k^2-a) • f + (2*k) • dy g

lemma lap_rot (c : Cells) (W : Field) (k a : ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (p : Pt) :
    lap (rot k f g) p = (2*c.U W p-a)*rot k f g p -
      rot k (coordOp c W k a f g) (coordOp c W k a g (-f)) p := by
  have hh : dy (-f) = -dy f := funext fun p => deriv.neg
  have hc := c2 (C_reg k)
  have hs := c2 (S_reg k)
  rw [rot,lap_sub (f := C k*f) (g := S k*g) (hc.mul hf).contDiffAt (hs.mul hg).contDiffAt,
    lap_mul hc hf,lap_mul hs hg,lap_C,lap_S,dy_C,dy_S,dx_C,dx_S]
  simp only [rot,coordOp,A,Cells.U,liftLine,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,
    Pi.smul_apply,Pi.mul_apply,smul_eq_mul,hh]
  ring

def residual (b : Frame c T) (w : H T) (k a : ℝ) :=
  op b w k - (↑(a+offset b w) : ℂ) • R b

def row (b : Frame c T) (w : H T) (k a : ℝ) (f g : H T) :=
  b.J w f + (k^2-a) • b.R f + (2*k) • b.Y g

lemma residual_re (b : Frame c T) (w : H T) (k a : ℝ) (x : Space T) :
    (residual b w k a x).ofLp.re = row b w k a x.ofLp.re x.ofLp.im := by
  simp [residual,op_apply,J,R,Z,row,Complex.mul_re,Complex.mul_im,pow_two]
  module

lemma residual_im (b : Frame c T) (w : H T) (k a : ℝ) (x : Space T) :
    (residual b w k a x).ofLp.im = row b w k a x.ofLp.im (-x.ofLp.re) := by
  simp [residual,op_apply,J,R,Z,row,Complex.mul_re,Complex.mul_im,pow_two]
  module

lemma row_input (b : Frame c T) (w f g : D T) (k a : ℝ) :
    ∃ v : D T, D.embed v = row b (b.input w) k a (b.input f) (b.input g) ∧
      v.val = coordOp c w.val k a f.val g.val := by
  rw [row,b.J_input,b.R_input,b.Y_input,← map_smul,← map_smul,← map_add,← map_add]
  exact ⟨_,rfl,rfl⟩

end Tangential.Floquet
