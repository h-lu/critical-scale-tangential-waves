module
public import Proofs.Graph.Green

/-! Linearized operators in graph coordinates. A kernel vector recovers
a classical field, and every classical L² kernel field is recovered. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace
variable {T : ℝ} {c : Cells} {f : Field} (b : Frame c T)

def J (x : H T) := ContinuousLinearMap.id ℝ (H T) - (2:ℝ) • b.prod x

lemma J_apply (x y : H T) : b.J x y = y - (2:ℝ) • b.prod x y := rfl
lemma J_green (x y z : H T) : ⟪b.J x y,b.R z⟫ = ⟪b.R y,b.J x z⟫ := by
  rw [J_apply,J_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    b.prod_green,b.R_green y z]

lemma J_input (w v : D T) :
    b.J (b.input w) (b.input v) =
    D.embed (b.opCore v - (2:ℝ) • (⟨_,w.good.mul v.good⟩ : D T)) := by
  rw [J_apply,b.prod_input,map_sub,map_smul]
  rfl

lemma J_iff (w : D T) (y : H T) (a : D T) :
    b.J (b.input w) y = D.embed a ↔
    (y : Field) =ᵐ[volume.restrict (region (some T))] (2:ℝ) • (w.val*(b.B y : Field)) + a.val := by
  have h := b.prod_ae (b.input w) y
  rw [b.B_val] at h
  have he := (Lp.coeFn_add ((2:ℝ) • b.prod (b.input w) y) (D.embed a)).trans
    (((Lp.coeFn_smul ..).trans (h.const_smul 2)).add (D.ae _))
  rw [J_apply,sub_eq_iff_eq_add']
  exact ⟨fun eq => (EventuallyEq.of_eq (congrArg (fun t : H T => (t : Field)) eq)).trans he,
    fun ha => Lp.ext (ha.trans he.symm)⟩

lemma J_classical (w : D T) (y : H T) (a : D T) (h : b.J (b.input w) y = D.embed a) :
    ContDiff ℝ 2 (b.B y : Field) ∧
      A c.upper (b.B y) = (2:ℝ) • (w.val*(b.B y : Field)) + a.val := by
  let G : ℂ × ℝ → ℝ := fun p =>
    2*(c.upper (coord p.1).1 - w.val (coord p.1))*p.2 - a.val (coord p.1)
  have hG : ContDiff ℝ 1 G := by
    have hz := coord.contDiff.comp (contDiff_fst (E:=ℂ) (F:=ℝ) (n:=(1:ℕ∞ω)))
    have hu := b.lines.isUpper.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hw := w.good.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have ha := a.good.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    exact ((contDiff_const.mul ((hu.comp (contDiff_fst.comp hz)).sub (hw.comp hz))).mul
      contDiff_snd).sub (ha.comp hz)
  let g := (2:ℝ) • (w.val*(b.B y : Field)) + a.val
  have hg : (b.principal 1 y : Field) =ᵐ[volume.restrict (region (some T))] g := by
    rw [b.principal_one]
    exact (b.J_iff w y a).mp h
  have hgc : Continuous g :=
    ((w.good.smooth.continuous.mul (b.B y).continuous).const_smul _).add a.good.smooth.continuous
  have hgp : Period g T := by
    have hw : Allowed (some T) (w.val*(b.B y : Field)) := ⟨b.pos,w.good.period.mul (b.period y)⟩
    exact ((hw.smul 2).add ⟨b.pos,a.good.period⟩).2
  have hh := b.physical_regular one_pos (one_mul T) y hg hgc hgp hG (fun z => by
    simp only [G,g,stretch_one,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring)
  simpa only [stretch_one] using hh

lemma J_kernel (w : D T) {y : H T} (h : b.J (b.input w) y = 0) :
    CellKernel (some T) (c.U w.val) (b.B y) := by
  have hh := b.J_classical w y 0 (by rw [map_zero,h])
  refine ⟨hh.1,⟨b.pos,b.period y⟩,b.B_l2 y,fun p => ?_⟩
  have he := congrFun hh.2 p
  simp only [A,Cells.U,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Submodule.coe_zero,Pi.zero_apply,liftLine] at he ⊢
  linarith only [he]

lemma J_preimage (w : D T) (h : CellKernel (some T) (c.U w.val) f) :
    ∃ y, b.J (b.input w) y = 0 ∧ (b.B y : Field) = f := by
  have hi := ((w.good.decay.bounded.l2_mul w.good.smooth.continuous h.2.2.1).const_smul (2:ℝ))
  let y := hi.toLp _
  have hf : (b.B y : Field) = f := by
    apply b.B_of_image h.1 h.2.1.2 h.2.2.1
    refine hi.coeFn_toLp.trans (EventuallyEq.of_eq ?_)
    ext p
    have he := h.2.2.2 p
    simp only [A,Cells.U,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      Pi.mul_apply,liftLine] at he ⊢
    linarith only [he]
  refine ⟨y,?_,hf⟩
  rw [← map_zero (D.embed (T:=T)),b.J_iff,hf,Submodule.coe_zero,add_zero]
  exact hi.coeFn_toLp

end Tangential.Galerkin.Frame

