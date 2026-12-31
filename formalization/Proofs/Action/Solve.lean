module
public import Proofs.Action.Odd

/-! The odd periodic Fredholm alternative in the smooth core. -/
public noncomputable section
namespace Tangential
open Galerkin
open scoped RealInnerProductSpace
variable {c : Cells} {T : ℝ} {W f : Field}

namespace Galerkin.Frame
variable (b : Frame c T) (h : AxisOrbit c W T)

lemma oddOp_unit {z : H T} (hz : (b.B z : Field) = dy W)
    (hj : b.J (b.input (h.core b.lines)) z = 0) :
    IsUnit (b.oddOp (b.input (h.core b.lines)) z) := by
  have hd := h.cell.1.1.differentiable (by decide)
  have hz' : z ≠ 0 := fun e => (h.least.varies.dy_ne hd) (by rw [← hz,e,map_zero]; rfl)
  have hx := (b.even_iff (b.input (h.core b.lines))).mp (by rw [b.B_val]; exact h.even)
  have ho := b.odd_of_B (y:=z) (by rw [hz]; exact h.even.odd hd)
  apply unit_of_compact_difference _ (b.oddOp_compact ..)
  intro y hy
  obtain ⟨he,hy',hp⟩ := b.oddOp_reduce hx ho hz' hj
    (f:=0) (by rw [map_zero,neg_zero]) (inner_zero_left _) hy
  have hs : CellKernel (some T) (c.U W) (b.B y) := b.J_kernel _ hy'
  have h0 (s : ℝ) : b.B y (s,0) = 0 := by
    have e := b.odd_B he s 0
    rw [neg_zero] at e
    linarith
  obtain ⟨a,ha⟩ := h.zero_trace b.lines (hs.slow b.lines h.cell) h0
  have he' : y = a • z := by
    apply b.B_injective
    dsimp only
    rw [map_smul,ha,← hz]
    rfl
  rw [he',real_inner_smul_right] at hp
  have hh := (mul_eq_zero.mp hp).resolve_right (mt inner_self_eq_zero.mp hz')
  rw [he',hh,zero_smul]

end Galerkin.Frame

lemma AxisOrbit.solve_odd (h : AxisOrbit c W T) (hc : c.Lines) (hf : Core T f)
    (ho : ∀ s z, f (s,-z) = -f (s,z)) (hp : pair (some T) f (dy W) = 0) :
    ∃ v : Field, Core T v ∧ (∀ s, v (s,0) = 0) ∧
      A c.upper v = (2:ℝ) • (W*v) + f := by
  obtain ⟨b⟩ := frame hc h.least.1
  have hk : CellKernel (some T) (c.U W) (dy W) :=
    h.cell.dy_kernel hc.isUpper ⟨h.least.1,h.least.2.1⟩
      (show FiniteEnds (some T) W from h.least.1)
  let x := b.input (h.core b.lines)
  let a : D T := ⟨f,hf⟩
  obtain ⟨z,hj,hz⟩ := b.J_preimage (h.core b.lines) hk
  have hu := b.oddOp_unit h hz hj
  let e := ContinuousLinearEquiv.ofUnit hu.unit
  let y := e.symm (D.embed a)
  have he : b.oddOp x z y = D.embed a := e.apply_symm_apply _
  have hd := h.cell.1.1.differentiable (by decide)
  have hz' : z ≠ 0 := fun e => (h.least.varies.dy_ne hd) (by rw [← hz,e,map_zero]; rfl)
  have hx := (b.even_iff x).mp (by unfold x; rw [b.B_val]; exact h.even)
  have hoz := b.odd_of_B (y:=z) (by rw [hz]; exact h.even.odd hd)
  have hoa : b.act .reverse (D.embed a) = -D.embed a := by
    rw [b.act_embed,← map_neg]
    apply congrArg D.embed
    apply Subtype.ext
    change stretch (-1) f = -f
    ext ⟨s,t⟩
    simp only [stretch_apply,neg_one_mul,ho,Pi.neg_apply]
  have hpa : ⟪D.embed a,b.R z⟫ = 0 := by
    rw [pair_of_ae (D.ae _) (b.R_ae _),hz]
    exact hp
  obtain ⟨hy,hy',_⟩ := b.oddOp_reduce hx hoz hz' hj hoa hpa he
  refine ⟨b.B y,b.jacobi_core _ _ hy',?_,(b.J_classical _ y a hy').2⟩
  intro s
  have hh := b.odd_B hy s 0
  rw [neg_zero] at hh
  linarith

end Tangential
