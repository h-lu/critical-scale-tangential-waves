module
public import Proofs.PhaseRadial.Gauge

/-! The transported translation kernel, its nonzero sine component and the compatibility condition. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def null (Z : Pt) := axis b (disk b Z)
def pinnedOp (Z : Pt) := pin b (ratio c Z) (disk b Z) (sine b Z)

lemma op_turn (r α : ℝ) (x y : H c.LStar) :
    op b r (turn b α x) (turn b α y) = turn b α (op b r x y) := by
  rw [op_apply,op_apply,b.principal_apply,b.principal_apply,turn,b.act_angular,b.act_prod,
    map_sub,map_add,map_smul,map_smul]

lemma axis_turn (hx : Core c.LStar (b.B x)) (α : ℝ) :
    axis b (turn b α x) = turn b α (axis b x) := by
  have hh : Core c.LStar (b.B (turn b α x)) := by
    rw [turn,b.act_B]
    exact Turn.core _ hx
  apply b.B_injective
  dsimp only
  rw [axis_value b hh,turn,b.act_B,b.act_B,axis_value b hx]
  exact dy_shift hx.diff _

lemma turn_inv (α : ℝ) (x : H c.LStar) : turn b α (turn b (-α) x) = x := by
  rw [compose,add_neg_cancel,zero]

lemma L_green (Z : Pt) (x y : H c.LStar) :
    ⟪L b Z x,b.R y⟫ = ⟪b.R x,L b Z y⟫ := green b _ _ _ _

include h

lemma L_spin (hz : action Z < c.jMax) (α : ℝ) (x : H c.LStar) :
    L b (spin α Z) (turn b α x) = turn b α (L b Z x) := by
  rw [L,L,ratio,ratio,spin_act,equivariant b h hz,op_turn]

lemma null_center (hz : action Z < c.jMax) :
    null b Z = turn b (angle Z) (axis b (center b (action Z))) :=
  axis_turn b (center_core b h ⟨act _,hz⟩) _

lemma null_pair (hz : action Z ∈ Ioo 0 c.jMax) : ⟪sine b Z,b.R (null b Z)⟫ ≠ 0 := by
  rw [sine,null_center b h hz.2,turn_inner]
  exact signal b h hz

lemma kernel (hz : action Z ∈ Ioo 0 c.jMax) (x : H c.LStar) :
    L b Z x = 0 ↔ ∃ a : ℝ, x = a • null b Z := by
  rw [null_center b h hz.2,L,disk]
  constructor
  · intro he
    have hh := congrArg (turn b (-angle Z)) he
    rw [← op_turn,compose,neg_add_cancel,zero,map_zero] at hh
    obtain ⟨a,ha⟩ := (simple b h hz _).mp hh
    exact ⟨a,by rw [← map_smul,← ha,turn_inv]⟩
  rintro ⟨a,rfl⟩
  rw [← map_smul,op_turn]
  exact (congrArg (turn b (angle Z)) ((simple b h hz _).mpr ⟨a,rfl⟩)).trans (map_zero _)

lemma null_eq (hz : action Z ∈ Ioo 0 c.jMax) : L b Z (null b Z) = 0 :=
  (kernel b h hz _).mpr ⟨1,(one_smul ℝ _).symm⟩

lemma compatible (hz : action Z ∈ Ioo 0 c.jMax) :
    ⟪forcing b Z,b.R (null b Z)⟫ = 0 := by
  have he := congrArg (fun y => ⟪y,b.R (null b Z)⟫) (radial_equation b h hz.2)
  simp only [inner_add_left,L_green b Z (E b Z) (null b Z),null_eq b h hz,
    inner_zero_right,real_inner_smul_left,zero_add,inner_zero_left] at he
  exact (mul_eq_zero.mp he).resolve_left (delta_ne h hz.2 hz.1)

lemma pinned_unit (hz : action Z ∈ Ioo 0 c.jMax) : IsUnit (pinnedOp b Z) := by
  obtain ⟨d⟩ := frame h.lines (div_pos tau_pos (h.k_pos hz))
  exact pin_unit b (principal_unit b d (div_pos (h.k_pos hz) h.lines.kStar_pos)
    (h.lines.ratio_period (h.k_pos hz))) (kernel b h hz) (null_pair b h hz)

end Tangential.PhaseRadial
