module
public import Proofs.Action.Solve

/-! A vanishing pairing would extend the infinitesimal variation
to a quadratic-growth Jacobi field with zero trace, contradicting
the two scalar data. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin
variable {c : Cells} {T a : ℝ} {W f v w : Field}

lemma zMul.dy_eq (hf : Differentiable ℝ f) (p : Pt) :
    dy (zMul f) p = f p + p.2*dy f p := by
  have hy : dy (Prod.snd : Field) = 1 := by ext p; simp [dy]
  rw [zMul,dy_mul differentiable_snd hf,hy]
  simp

lemma zMul.second (hf : ContDiff ℝ 2 f) (p : Pt) :
    lap (zMul (zMul f)) p = p.2^2*lap f p + 4*p.2*dy f p + 2*f p := by
  rw [lap_eq (reg hf),lap_eq hf,dy_eq (hf.differentiable (by decide))]
  ring

def quadraticField (W v w : Field) (a : ℝ) := w + zMul v + (a/2) • zMul (zMul (dy W))

lemma PositiveCell.quadratic (h : PositiveCell c.upper W) (hc : c.Lines)
    (hp : Period W T) (hv : Core T v) (hw : Core T w)
    (he : A c.upper v = (2:ℝ) • (W*v) + (-2*a) • K W)
    (hh : A c.upper w = (2:ℝ) • (W*w) + ((2:ℝ) • dy v + a • dy W)) :
    SlowJacobi (c.U W) (quadraticField W v w a) := by
  have hd := (h.core hc.isUpper hp).second
  have hv' := c2 hv.smooth
  have hw' := c2 hw.smooth
  have hd' := c2 hd.smooth
  have h1 : ContDiff ℝ 2 (w + zMul v) := hw'.add (zMul.reg hv')
  have h2 : ContDiff ℝ 2 ((a/2) • zMul (zMul (dy W))) :=
    (zMul.reg (zMul.reg hd')).const_smul (a/2)
  refine ⟨h1.add h2,fun p => ?_,(hw.decay.bounded.subexp.add
    hv.decay.bounded.subexp.linear).add (hd.decay.bounded.subexp.linear.linear.smul _)⟩
  rw [quadraticField,lap_add h1.contDiffAt h2.contDiffAt,
    lap_add hw'.contDiffAt (zMul.reg hv').contDiffAt,zMul.lap_eq hv',lap_smul,
    Pi.smul_apply,zMul.second hd',h.lap_dy_eq hc.isUpper]
  have e := congrFun he p
  have e' := congrFun hh p
  simp only [A,K,zMul,Cells.U,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,liftLine] at e e' ⊢
  linear_combination e' + p.2 * e

lemma AxisOrbit.pair_ne (h : AxisOrbit c W T) (hc : c.Lines) (hv : Core T v)
    (hev : EvenZ v) (he : A c.upper v = (2:ℝ) • (W*v) + (-2*a) • K W)
    (hs : c.signal v 0 ≠ 0) :
    2*pair (some T) (dy v) (dy W) + a*pair (some T) (dy W) (dy W) ≠ 0 := by
  have hd := (h.cell.core hc.isUpper h.least.2.1).second
  have hW := h.cell.1.1.differentiable (by decide)
  intro hz
  let f := (2:ℝ) • dy v + a • dy W
  have hf : Core T f := (hv.second.smul _).add (hd.smul _)
  have ho (s z : ℝ) : f (s,-z) = -f (s,z) := by
    simp only [f,Pi.add_apply,Pi.smul_apply,hev.odd hv.diff,h.even.odd hW,smul_neg,neg_add]
  have hp : pair (some T) f (dy W) = 0 := by
    unfold f
    rw [pair_add (hv.second.smul 2).l2 (hd.smul a).l2 hd.l2,
      pair_smul,pair_smul]
    exact hz
  obtain ⟨w,hw,h0,hw'⟩ := h.solve_odd hc hf ho hp
  have hq := h.cell.quadratic hc h.least.2.1 hv hw he hw'
  obtain ⟨b,hb⟩ := h.zero_trace hc hq (fun s => by simp [quadraticField,zMul,h0])
  have ht (s : ℝ) : v (s,0) = 0 := by
    have h1 := congrFun hb (s,0+T)
    have h2 : w (s,0+T) = w (s,0) := congrFun hw.period (s,0)
    have h3 : v (s,0+T) = v (s,0) := congrFun hv.period (s,0)
    have h4 : dy W (s,0+T) = dy W (s,0) := congrFun hd.period (s,0)
    rw [zero_add] at h2 h3 h4
    simp only [quadraticField,zMul,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      h2,h3,h4,h0,h.even.dy_zero hW,mul_zero,zero_add,add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h.least.1.ne'
  apply hs
  rw [hc.signal_eq]
  simp [ht]

end Tangential
