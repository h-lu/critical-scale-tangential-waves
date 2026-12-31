module
public import Proofs.Action.Mean

/-! Differentiation along the local chart and nonvanishing of
the derivative of angular kinetic mass. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology RealInnerProductSpace
variable {c : Cells} {T a : ℝ} {W : Field} {b : Frame c T} {x y : H T}
  {h : AxisOrbit c W T} {g : ℝ → ℝ × H T}

structure Velocity (b : Frame c T) (x : H T) (a : ℝ) (y : H T) : Prop where
  signal : c.signal (b.B y) 0 = 1
  even : EvenZ (b.B y)
  linear : b.J x y = (-2*a) • b.angularOp x

lemma AxisRoot.tangent (hg : b.AxisRoot h g) (hd : HasDerivAt g (a,y) (c.signal W 0)) :
    b.Velocity (b.input (h.core b.lines)) a y := by
  let u := c.signal W 0
  let x := b.input (h.core b.lines)
  have hx : b.act .reverse x = x := (b.even_iff x).mp (by
    unfold x
    rw [b.B_val]
    exact h.even)
  have hh : HasFDerivAt (fun p => b.axisEq (u,p)) (b.axisDiff x u) (g u) := by
    rw [show g u = (1,x) from hg.value]
    exact b.axisDiff_at _ _
  have he : b.axisDiff x u (a,y) = (1,0) := by
    have h1 := hh.comp_hasDerivAt u hd
    have h2 := ((hasDerivAt_id' u).sub_const u).prodMk (hasDerivAt_const u (0 : H T))
    exact h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [hg.root] with t ht
      rw [b.axisEq_iff t (g t).1 (g t).2] at ht
      have he' := (b.axisEq_iff _ _ _).mpr ht
      rw [axisEq,Prod.mk_eq_zero] at he'
      simp only [Function.comp_apply,axisEq,ht.1,he'.2]))
  rw [b.axisDiff_apply,Prod.mk.injEq,sub_eq_zero] at he
  have hy : b.act .reverse y = y :=
    (congrArg _ he.2).trans ((b.evenPart_fixed _).trans he.2.symm)
  refine ⟨he.1,(b.even_iff _).mpr hy,?_⟩
  have hh' := he.2
  rw [map_sub,map_smul,map_smul,b.evenPart_prod hx hy,b.evenPart_angular hx] at hh'
  change b.J x y = (-2*a) • b.angularOp x
  rw [J_apply,neg_mul,neg_smul,sub_eq_iff_eq_add,add_comm]
  exact hh'.trans (sub_eq_add_neg ..)

lemma AxisRoot.velocity (hg : b.AxisRoot h g) :
    ∃ a y, HasDerivAt g (a,y) (c.signal W 0) ∧ b.Velocity (b.input (h.core b.lines)) a y := by
  have hd := hg.analytic.differentiableAt.hasDerivAt
  exact ⟨_,_,hd,hg.tangent hd⟩

lemma Velocity.nonzero (h : AxisOrbit c W T)
    (hd : b.Velocity (b.input (h.core b.lines)) a y) :
    2*⟪b.R y,b.angularOp (b.input (h.core b.lines))⟫ +
      a*⟪b.R (b.input (h.core b.lines)),b.angularOp (b.input (h.core b.lines))⟫ ≠ 0 := by
  let w := h.core b.lines
  let f := (-2*a) • (⟨_,w.good.angular⟩ : D T)
  have hf : b.J (b.input w) y = D.embed f := by
    rw [hd.linear,b.angularOp_input]
    exact (map_smul D.embed _ _).symm
  have hv := b.jacobi_core w f hf
  have hp := h.pair_ne b.lines hv hd.even (a:=a) (b.J_classical w y f hf).2
    (hd.signal.trans_ne one_ne_zero)
  have hw := h.cell.core b.lines.isUpper h.least.2.1
  rw [b.angularOp_input,b.R_input,pair_of_ae (b.R_ae _) (D.ae _),pair_of_ae (D.ae _) (D.ae _)]
  rw [← k_pair b.pos hv hw,← k_pair b.pos hw hw] at hp
  exact hp

end Tangential.Galerkin.Frame
