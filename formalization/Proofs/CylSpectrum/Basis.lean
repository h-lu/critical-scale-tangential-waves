module
public import Proofs.CylSpectrum.Resolvent

/-! A complete list of smooth eigenvectors of the weighted problem. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

structure Resolution where
  basis : HilbertBasis ℕ ℝ (H T)
  l : ℕ → ℝ
  source : ℕ → H T
  mono : Monotone l
  top : Tendsto l atTop atTop
  mass : ∀ i, d.embed (source i) = basis i
  eq : ∀ i, d.Equation (source i) (l i)

theorem resolution : Nonempty d.Resolution := by
  obtain ⟨s,e,ν,he,hn,hv⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
    d.res_compact d.res_symm (LinearMap.ker_eq_bot.mpr d.res_inj)
  obtain ⟨l,X,h₁,h₂,h₃⟩ := d.res_levels e ν hn (by rw [he]; exact hv)
  have := d.infinite e
  obtain ⟨p,hp,ht⟩ := Floquet.enumeration l h₃
  obtain ⟨B,hB⟩ := Wall.System.reorder e p
  exact ⟨B,l ∘ p,X ∘ p,hp,ht,fun i => (h₁ _).trans (hB i).symm,fun i => h₂ _⟩

lemma solve (h : d.Equation x l) :
    CylPatch.Solves d.coeff d.frame ((l+d.offset) • d.den) 0 x := by
  have ha : Allowed (some T) M := ⟨d.frame.pos,d.smooth.per⟩
  refine ⟨?_,⟨contDiff_const,rfl⟩,?_⟩
  · change Smooth T ((l+d.offset) • (d.den:Field))
    rw [d.den_eq]
    exact ⟨d.smooth.reg.const_smul (l+d.offset),(ha.smul (l+d.offset)).2⟩
  change ⇑(d.op x - Wall.mult ((l+d.offset) • d.den) (d.frame.R x)) =ᵐ[_] _
  rw [show d.op x = _ from h,embed,ContinuousLinearMap.comp_apply,
    d.WW,map_smul,smul_apply,sub_self]
  exact Lp.coeFn_zero ..

lemma equation_point (h : d.Equation x l) :
    d.L (d.frame.B x) = (l+d.offset) • (M * (d.frame.B x : Field)) := by
  have he := (d.solve h).classical
  rw [d.expression (c2 (d.solve h).smooth.reg),sub_eq_zero] at he
  rw [he]
  change ((l+d.offset) • (d.den:Field)) * _ = _
  rw [d.den_eq,smul_mul_assoc]

lemma value_nonzero (hx : d.embed x ≠ 0) : (d.frame.B x:Field) ≠ 0 := by
  intro h
  have he : d.frame.R x = 0 := Lp.ext <| (d.frame.R_ae x).trans <|
    (EventuallyEq.of_eq h).trans (Lp.coeFn_zero ..).symm
  apply hx
  rw [embed,ContinuousLinearMap.comp_apply,he,map_zero]

lemma equation_mode (h : d.Equation x l) (hx : d.embed x ≠ 0) :
    mode T M V l (d.frame.B x) := by
  refine ⟨d.value_nonzero hx,d.frame.period x,c2 (d.solve h).smooth.reg,d.frame.B_l2 x,fun p => ?_⟩
  rw [d.point,d.equation_point h,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_assoc]

lemma J_embed (x : H T) : d.J (d.frame.B x) = d.embed x := d.J_ae (d.frame.R_ae x)

lemma weak_eigen (h : d.Equation x l) (hF : CellForm (some T) F) :
    d.B (jet (d.frame.B x)) F = (l+d.offset) * ⟪d.embed x,d.J F.1⟫ := by
  have hs := (d.solve h).smooth
  rw [d.comm,d.weak hF (d.strong hs) ((Lp.memLp _).ae_eq (d.image hs)),
    d.J_ae hF.l2.coeFn_toLp,embed,ContinuousLinearMap.comp_apply,
    d.inner (d.frame.R_ae x) hF.l2.coeFn_toLp,d.equation_point h,pair_smul_right,pair_comm]
  rfl

end System

end Tangential.CylForm
