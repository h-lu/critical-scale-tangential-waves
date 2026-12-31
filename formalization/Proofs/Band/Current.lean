module
public import Proofs.Band.Overlap

/-! Exact boundary identity for the level. No modulus or real-part
inequality is taken until the two endpoint contributions are combined. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist
open scoped Topology ContDiff
variable {c : Cells} {T β a : ℝ} {W f g : Field} {v : CField}

def current (f g : Field) := f*dy g - dy f*g

lemma current_deriv (hf : Core 0 f) (hg : Core 0 g)
    (he : ∀ p, f p*lap g p - lap f p*g p = a*(f p*g p)) (z : ℝ) :
    HasDerivAt (sectionInt (current f g)) (a*sectionInt (f*g) z) z := by
  have hk : Core 0 (current f g) := (hf.mul hg.second).sub (hf.second.mul hg)
  have hi := hk.decay.integral_dy hk.second.decay hk.diff z
  have h₀ := NormalDecay.green_x (c2 hf.smooth) (c2 hg.smooth) hf.decay hf.first.decay
    hf.first.first.decay hg.decay hg.first.decay hg.first.first.decay z
  let H := dx (dx f)*g - f*dx (dx g)
  have hd : NormalDecay H :=
    (hf.first.first.decay.prod hg.decay).sub (hf.decay.prod hg.first.first.decay)
  have hl : sectionInt H z = 0 := by
    rw [show H = _ from rfl,(hf.first.first.decay.prod hg.decay).int_sub
      (hf.decay.prod hg.first.first.decay),h₀,sub_self]
  have hh : dy (current f g) = H + a • (f*g) := by
    rw [current,dy_sub (hf.mul hg.second).diff (hf.second.mul hg).diff,
      dy_mul hf.diff hg.second.diff,dy_mul hf.second.diff hg.diff]
    ext p
    have hp := he p
    simp only [H,lap,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul] at hp ⊢
    linear_combination hp
  have ha : sectionInt (a • (f*g)) z = a*sectionInt (f*g) z := integral_const_mul _ _
  rw [hh,hd.int_add (g:=a • (f*g)) ((hf.decay.prod hg.decay).scale a),hl,zero_add,ha] at hi
  exact hi

lemma wronskian (hc : c.Lines) (hw : Wave c.upper W T)
    (hf : Core 0 f) (he : ∀ p, lap f p = (2*c.U W p-a)*f p) :
    a*(∫ p in belt (-(T/2)) (T/2), f p * dy W p) =
      ∫ s, (f (s,T/2)-f (s,-(T/2)))*dy (dy W) (s,T/2) := by
  have hg := core_zero (hw.1.core hc.isUpper hw.2.2.1).second
  have hd (p) : f p*lap (dy W) p - lap f p*dy W p = a*(f p*dy W p) := by
    rw [he,hw.1.lap_dy_eq hc.isUpper]
    simp only [Cells.U,Pi.sub_apply,liftLine]
    ring
  have hk := current_deriv hf hg hd
  have hh := hf.mul hg
  have hs : Continuous (sectionInt (f*dy W)) :=
    continuous_iff_continuousAt.mpr fun z => (hh.decay.integral_dy
      hh.second.decay hh.diff z).continuousAt
  have h0 : ∀ s, dy W (s,-(T/2)) = 0 := fun s => by
    rw [hw.2.2.2.1.odd (hw.1.1.1.differentiable (by decide)),hw.dy_half,neg_zero]
  have hy (s : ℝ) : dy (dy W) (s,-(T/2)) = dy (dy W) (s,T/2) := by
    have hp := (hw.1.core hc.isUpper hw.2.2.1).second.second.period
    simpa only [shift,show -(T/2)+T=T/2 by ring] using (congrFun hp (s,-(T/2))).symm
  change a*(∫ p in belt (-(T/2)) (T/2), (f*dy W) p) = _
  rw [sections hw.2.1 hh,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hk z)
      ((continuous_const.mul hs).intervalIntegrable _ _)]
  have hi := hf.decay.prod hg.second.decay
  have hl := hi.slice (-(T/2))
  simp only [Pi.mul_apply,hy] at hl
  simp only [sectionInt,current,Pi.sub_apply,Pi.mul_apply,hw.dy_half,h0,hy,mul_zero,sub_zero,sub_mul]
  exact (integral_sub (hi.slice _) hl).symm

lemma Mode.identity (h : Mode c T β a W v) (hc : c.Lines) :
    a * overlap T W v =
      ∫ s, ((v (s,T/2)).re-(v (s,-(T/2))).re)*dy (dy W) (s,T/2) :=
  wronskian hc h.wave (h.rapid hc).1 (equation_iff.mp h.eq).2.2.2.1

end Tangential.Band
