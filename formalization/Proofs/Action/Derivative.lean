module
public import Proofs.Action.Read

/-! Differential relation between physical stress and action.
The coefficient is the full physical period divided by tau. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology RealInnerProductSpace
variable {c : Cells} {T a u : ℝ} {W : Field} {b : Frame c T} {x y : H T}
  {Y : ℝ → H T} {h : AxisOrbit c W T} {g : ℝ → ℝ × H T}

lemma graphCubic_deriv (b : Frame c T) (hd : HasDerivAt Y y u) :
    HasDerivAt (fun t => b.graphCubic (Y t)) (3*⟪b.R y,b.prod (Y u) (Y u)⟫) u := by
  have hh := (b.prod.hasFDerivAt.comp_hasDerivAt u hd).clm_apply hd
  have hu := (b.R.hasFDerivAt.comp_hasDerivAt u hd).inner ℝ hh
  simp only [Function.comp_apply,inner_add_right,b.prod_comm y (Y u)] at hu
  rwa [real_inner_comm (b.prod (Y u) y) (b.R (Y u)),b.prod_green,
    show ∀ t : ℝ, t+t+t = 3*t by intro t; ring] at hu

lemma massZ_deriv (b : Frame c T) (hd : HasDerivAt Y y u) :
    HasDerivAt (fun t => b.massZ (Y t)) (2*⟪b.R y,b.angularOp (Y u)⟫) u := by
  have hu := (b.R.hasFDerivAt.comp_hasDerivAt u hd).inner ℝ
    (b.angularOp.hasFDerivAt.comp_hasDerivAt u hd)
  simp only [Function.comp_apply] at hu
  rwa [← b.angular_green,real_inner_comm _ (b.angularOp _),← two_mul] at hu

lemma Velocity.cubic (hd : b.Velocity x a y) (he : b.prod x x = x) :
    ⟪b.R y,b.prod x x⟫ = 2*a*b.massZ x := by
  have e := b.J_green x y x
  have h1 : b.J x x = -x := by
    rw [J_apply,he,two_smul]; abel
  rw [hd.linear,h1,real_inner_smul_left,inner_neg_right,real_inner_comm _ (b.angularOp x)] at e
  rw [he,massZ]
  linarith only [e]

lemma Velocity.derivatives (hd : b.Velocity x a y) (he : b.prod x x = x)
    (hg : g u = (1,x)) (h' : HasDerivAt g (a,y) u) :
    let m := 2*⟪b.R y,b.angularOp x⟫ + a*b.massZ x
    HasDerivAt (fun t => b.stressRead (g t)) (-m/T) u ∧
    HasDerivAt (fun t => b.actionRead (g t)) (m/tau) u := by
  have hr : HasDerivAt (fun t => (g t).1) a u :=
    (ContinuousLinearMap.fst ℝ ℝ (H T)).hasFDerivAt.comp_hasDerivAt u h'
  have hy : HasDerivAt (fun t => (g t).2) y u :=
    (ContinuousLinearMap.snd ℝ ℝ (H T)).hasFDerivAt.comp_hasDerivAt u h'
  have ha := b.massZ_deriv hy
  have hc := ((b.graphCubic_deriv hy).div_const 6).sub ((hr.fun_pow 2).mul ha)
  have hj := (hr.mul ha).div_const tau
  simp only [hg,hd.cubic he,Nat.cast_ofNat,one_pow,mul_one,one_mul] at hc hj
  constructor
  · convert hc.div_const T using 1 <;> first | rfl | ring
  convert hj using 1 <;> first | rfl | ring

lemma AxisRoot.derivatives (hg : b.AxisRoot h g) :
    ∃ m : ℝ, m ≠ 0 ∧
      HasDerivAt (fun t => b.stressRead (g t)) m (c.signal W 0) ∧
      HasDerivAt (fun t => b.actionRead (g t)) (-T/tau*m) (c.signal W 0) := by
  obtain ⟨a,y,hd,hv⟩ := hg.velocity
  let x := b.input (h.core b.lines)
  let r := 2*⟪b.R y,b.angularOp x⟫ + a*b.massZ x
  have hn : r ≠ 0 := hv.nonzero h
  have he : b.prod x x = x := by
    have hh := ((b.axisEq_iff _ _ _).mp (b.axisEq_base h)).2.2
    rw [equationMap,b.principal_one,sub_eq_zero] at hh
    exact hh.symm
  obtain ⟨hs,hj⟩ := hv.derivatives he hg.value hd
  refine ⟨-r/T,div_ne_zero (neg_ne_zero.mpr hn) b.pos.ne',hs,?_⟩
  rw [show -T/tau*(-r/T) = r/tau by have := b.pos; field_simp]
  exact hj

end Tangential.Galerkin.Frame
