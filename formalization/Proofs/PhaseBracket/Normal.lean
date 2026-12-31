module
public import Proofs.PhaseBracket.Velocity

/-! Eliminating the boundary term by integration along the whole normal line. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

def Parallel (U : Set Point) (a u v : Data) :=
  ∀ p ∈ U, ∀ q : Point, q.1 = 0 → q.2.1 = 0 → ∀ s, step q u p s = a p s * step q v p s

lemma Parallel.zero (h : Parallel U a u v) (hp : p ∈ U) : bracket u v p = 0 := by
  funext s
  rw [value,h p hp ex rfl rfl,h p hp ey rfl rfl]
  simp only [Pi.zero_apply]
  ring

lemma antisymm (u v : Data) : bracket u v = -bracket v u := by
  funext p s
  rw [value,Pi.neg_apply,Pi.neg_apply,value]
  ring

lemma normal (hu : Family U u) (hv : Family U v) (hp : p ∈ U) :
    dn (bracket u v) p = (bracket (dn u) v + bracket u (dn v)) p := by
  funext s
  have ha (q) := hu.normal.next hu.param hu.d.param q p hp s
  have hb (q) := hv.normal.next hv.param hv.d.param q p hp s
  have he := ((ha ex).mul (hb ey)).sub ((ha ey).mul (hb ex))
  change deriv (step ex u p * step ey v p - step ey u p * step ex v p) s = _
  rw [he.deriv,Pi.add_apply,Pi.add_apply,value,value]
  ring

lemma integral_zero (hu : Family U u) (hp : p ∈ U) : total (dn u) p = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (hu.normal p hp)
    (PhaseLine.integrable hu.d.param hp) (PhaseLine.integrable hu.param hp)

lemma additive (hu : Family U u) (hv : Family U v) (hw : Family U w) (hp : p ∈ U) :
    bracket u (v+w) p = bracket u v p + bracket u w p := by
  funext s
  have he (q : Point) : step q (v+w) p s = step q v p s + step q w p s :=
    DFunLike.congr_fun ((hv.param.base.diff hp s).hasFDerivAt.add
      (hw.param.base.diff hp s).hasFDerivAt).fderiv q
  rw [Pi.add_apply,value,value,value,he,he]
  ring

lemma derivative_area (hu : Family U u) (hv : Family U v) (hw : Family U w)
    (hd : ∀ p ∈ U, ContDiffAt ℝ ∞ V p) (hp : p ∈ U) (hV : TraceFree V p)
    (hx : Parallel U a (vary V u) v) (hy : Parallel U a w (dn u)) :
    fderiv ℝ (area u v) p (V p) = total (bracket u (vary V v + dn w)) p := by
  have he : step (V p) (bracket u v) p = bracket u (vary V v) p := by
    change vary V _ p = _
    rw [transport hu hv hp hV,Pi.add_apply,hx.zero hp,zero_add]
  have hn : bracket u (dn w) p = dn (bracket u w) p := by
    rw [normal hu hw hp,Pi.add_apply,antisymm (dn u),Pi.neg_apply,hy.zero hp,neg_zero,zero_add]
  have hz := integral_zero (regular hu hw) hp
  rw [area_d hu hv hp]
  simp only [total,he,additive hu (hv.field hd) hw.d hp,hn]
  rw [integral_add' (PhaseLine.integrable (regular hu (hv.field hd)).param hp)
    (PhaseLine.integrable (regular hu hw).d.param hp),show (∫ s, dn (bracket u w) p s) = 0
    from hz,add_zero]

end Tangential.PhaseBracket
