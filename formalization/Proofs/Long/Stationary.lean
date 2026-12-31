module
public import Proofs.Long.Unique

/-! A stationary period produces a nonzero periodic even Jacobi
field. The speed derivative vanishes in the fixed cylinder chart,
so no secular term remains upon changing the axis. -/
public noncomputable section
namespace Tangential
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {u t : ℝ} {W D : Field}

lemma SlowJacobi.rotate (hd : SlowJacobi (c.U W) D) (hb : BoundedField (shift D t)) :
    SlowJacobi (c.U (shift W t)) (shift D t) := by
  refine ⟨smooth_shift hd.reg t,fun p => ?_,hb.subexp⟩
  rw [lap_shift hd.reg]
  exact hd.eq (p.1,p.2+t)

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma stationary (hu : u ∈ Ioo 0 c.lineValue) (hp : deriv P u = 0) :
    ∃ v, Core (P u) v ∧ EvenZ v ∧ SlowJacobi (c.U (crestPath F P u)) v ∧ v ≠ 0 := by
  have hw := h.solution u hu
  obtain ⟨b⟩ := frame h.lines hw.least.1
  obtain ⟨g,hg,_,h1,he⟩ := h.chart hu b
  obtain ⟨a,y,hd,hv⟩ := hg.velocity
  rw [h.coordinate u hu] at hd
  have hr : HasDerivAt (fun t => (g t).1) a u :=
    (ContinuousLinearMap.fst ℝ ℝ (H (P u))).hasFDerivAt.comp_hasDerivAt u hd
  have hD := ((hasDerivAt_const u (P u)).div hr (show (g u).1 ≠ 0 by rw [h1]; norm_num))
    |>.congr_of_eventuallyEq (f₁:=P) (he.mono fun _ hv => hv.2.2)
  have h0 := hD.deriv
  simp only [hp,h1,zero_mul,zero_sub,one_pow,div_one,eq_neg_iff_add_eq_zero,zero_add] at h0
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show P u * a = 0 by linarith)).resolve_left hw.least.1.ne'
  have hj := hv.linear
  rw [ha,mul_zero,zero_smul] at hj
  let w := hw.toAxisOrbit.core b.lines
  have hk := b.J_kernel w hj
  have hs : SlowJacobi (c.U (F u)) (b.B y) := hk.slow b.lines hw.cell
  have hy := b.jacobi_core w 0 (x:=y) (by rw [map_zero]; exact hj)
  have ht := hy.rotate (P u/2)
  refine ⟨_,ht,hv.even.shift_half hy.period,hs.rotate ht.decay.bounded,fun hn => ?_⟩
  have hzero : (b.B y : Field) = 0 := by
    have hh := congrArg (fun f => shift f (-(P u/2))) hn
    rw [← shift_add,neg_add_cancel,shift_zero] at hh
    exact hh
  have hh := hv.signal
  rw [hzero,c.signal_zero] at hh
  exact zero_ne_one hh

lemma length_stationary (ht : t ∈ Ioo 0 c.HStar) (hp : deriv (c.lengthH F P) t = 0) :
    ∃ v, Core (c.lengthH F P t) v ∧ EvenZ v ∧
      SlowJacobi (c.U (c.centerH F P t)) v ∧ v ≠ 0 := by
  have hi := h.inv_mem ht
  have hd := ((h.analytic_period hi).differentiableAt.hasDerivAt.comp t (h.inv_analytic ht).2)
  have hh := hd.deriv.symm.trans hp
  exact h.stationary hi ((mul_eq_zero.mp hh).resolve_right
    (inv_ne_zero (h.differentials hi).2.2.1))

lemma regular_long (hq : c.PulseStatement) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), deriv (c.lengthH F P) H ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT h.lines.hStar_pos,h.length_zero.eventually
    (h.lines.periodic_zero hq)] with H hH hz hp
  obtain ⟨v,hv,he,hs,hn⟩ := h.length_stationary hH hp
  exact hn (hz _ _ _ ((h.waveH hH).1.jacobi_chord he hs) hv.decay hv.period)

end ValleyPath
end Tangential
