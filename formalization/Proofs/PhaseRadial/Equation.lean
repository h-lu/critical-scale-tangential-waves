module
public import Proofs.PhaseRadial.Path

/-! The infinitesimal action change solves the homogeneous coupled Jacobi equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma equation_deriv {Y : ℝ → H c.LStar} {k : Line}
    (hy : HasDerivAt Y y 1) (hk : HasDerivAt k d 1) :
    HasDerivAt (fun t => b.equationMap (k t/c.kStar) (Y t))
      (op b (k 1/c.kStar) (Y 1) y +
        d • ((2*k 1/c.kStar^2) • b.angularOp (Y 1))) 1 := by
  have ht := (((hk.div_const c.kStar).fun_pow 2).sub_const 1).smul
    (b.angularOp.hasFDerivAt.comp_hasDerivAt 1 hy)
  have hm := (b.prod.hasFDerivAt.comp_hasDerivAt 1 hy).clm_apply hy
  have he := (hy.add ht).sub hm
  simp only [Function.comp_apply,b.prod_comm y (Y 1),Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  rw [op_apply,b.principal_apply,smul_smul,
    show d * (2*k 1/c.kStar^2) = 2 * (k 1 / c.kStar) * (d/c.kStar) by ring]
  convert he using 1
  · rfl
  rw [two_smul]; abel

include h

theorem radial_equation (hz : action Z < c.jMax) :
    L b Z (E b Z) + delta c Z • forcing b Z = 0 := by
  have hd := equation_deriv b (disk_deriv b h hz) (speed_deriv h hz)
  rw [initial] at hd
  exact hd.unique ((hasDerivAt_const (1:ℝ) (0 : H c.LStar)).congr_of_eventuallyEq
    ((inside hz).mono fun t ht => solves b h ht))

lemma E_spin (hz : action Z < c.jMax) (α : ℝ) :
    E b (spin α Z) = turn b α (E b Z) := by
  have ht := (turn b α).hasFDerivAt.comp_hasDerivAt 1 (disk_deriv b h hz)
  refine (disk_deriv b h (show action (spin α Z) < c.jMax by rwa [spin_act])).unique
    (ht.congr_of_eventuallyEq ?_)
  filter_upwards [inside hz] with t ht
  have he : dilation (spin α Z) t = spin α (dilation Z t) := by
    simp only [dilation,spin,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    congr 1 <;> ring
  exact (congrArg (disk b) he).trans (equivariant b h ht α)

end Tangential.PhaseRadial
