module
public import Proofs.Continuation.Jacobi

/-! Differentiating the physical wave at fixed space coordinate adds
the infinitesimal change of scale to the periodic derivative. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory
variable {c : Cells} {T a : ℝ} {W v f : Field}

def zMul (f : Field) := (Prod.snd : Field)*f

lemma zMul.reg (h : ContDiff ℝ 2 f) : ContDiff ℝ 2 (zMul f) := contDiff_snd.mul h

lemma zMul.lap_eq (h : ContDiff ℝ 2 f) (p : Pt) :
    lap (zMul f) p = p.2*lap f p + 2*dy f p := by
  have hx : dx (Prod.snd : Field) = 0 := by ext p; simp [dx]
  have hy : dy (Prod.snd : Field) = 1 := by ext p; simp [dy]
  have hl : lap (Prod.snd : Field) = 0 := by
    rw [lap,hx,hy,dx_zero,zero_add]
    ext p
    simp [dy]
  rw [zMul,lap_mul contDiff_snd h,hl,hx,hy]
  simp

def physicalVariation (W v : Field) (a : ℝ) := v + a • zMul (dy W)

lemma EvenZ.variation (hw : EvenZ W) (hd : Differentiable ℝ W) (hv : EvenZ v) (a : ℝ) :
    EvenZ (physicalVariation W v a) := by
  intro s z
  simp only [physicalVariation,zMul,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,hv _ _,
    hw.odd hd,neg_mul_neg]

lemma Cells.Lines.variation_signal (hc : c.Lines) (W v : Field) (a : ℝ) :
    c.signal (physicalVariation W v a) 0 = c.signal v 0 := by
  rw [hc.signal_eq,hc.signal_eq]
  simp [physicalVariation,zMul]

lemma PositiveCell.variation (hw : PositiveCell c.upper W) (hc : c.Lines)
    (hp : Period W T) (hv : Core T v)
    (he : A c.upper v = (2:ℝ) • (W*v) + (-2*a) • K W) :
    SlowJacobi (c.U W) (physicalVariation W v a) := by
  have hψ := (hw.core hc.isUpper hp).second
  have hd := c2 hψ.smooth
  have hZ : ContDiff ℝ 2 (a • zMul (dy W)) := (zMul.reg hd).const_smul a
  refine ⟨(c2 hv.smooth).add hZ,fun x => ?_,
    hv.decay.bounded.subexp.add (hψ.decay.bounded.subexp.linear.smul a)⟩
  rw [physicalVariation,lap_add (c2 hv.smooth).contDiffAt hZ.contDiffAt,lap_smul,
    Pi.smul_apply,zMul.lap_eq hd,hw.lap_dy_eq hc.isUpper]
  have h := congrFun he x
  simp only [A,K,zMul,Cells.U,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,liftLine] at h ⊢
  linear_combination h

lemma physicalVariation.zero (hv : Period v T) (hp : Period (dy W) T) (ht : 0 < T)
    (hd : dy W ≠ 0) (h : physicalVariation W v a = 0) : a = 0 ∧ v = 0 := by
  have hh (x : Pt) : a*T*dy W x = 0 := by
    have h1 := congrFun (congrArg (fun f => shift f T) h) x
    have h0 := congrFun h x
    simp only [physicalVariation,zMul,shift,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.zero_apply,
      smul_eq_mul] at h1 h0
    change v (x.1,x.2+T) + a*((x.2+T)*dy W (x.1,x.2+T)) = 0 at h1
    have h2 : v (x.1,x.2+T) = v x := congrFun hv x
    have h3 : dy W (x.1,x.2+T) = dy W x := congrFun hp x
    rw [h2,h3] at h1
    linear_combination h1 - h0
  have ha : a = 0 := by
    by_contra hn
    exact hd (funext fun x => (mul_eq_zero.mp (hh x)).resolve_left (mul_ne_zero hn ht.ne'))
  exact ⟨ha,by simpa [physicalVariation,ha] using h⟩

lemma Cells.Lines.fixed_value (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hp : Least W T) (hew : EvenZ W) (hv : Core T v) (hev : EvenZ v)
    (he : A c.upper v = (2:ℝ) • (W*v) + (-2*a) • K W) (hs : c.signal v 0 = 0) :
    a = 0 ∧ v = 0 := by
  have hd := hw.1.1.differentiable (by decide)
  exact physicalVariation.zero hv.period (hp.2.1.dy hd) hp.1 (hp.varies.dy_ne hd)
    (hc.slow_even hw (hw.variation hc hp.2.1 hv he) (hew.variation hd hev _)
      ((hc.variation_signal ..).trans hs))

end Tangential
