module
public import Proofs.ModeChart.Uniform

/-! Bounds carried by a mode translated to its weighted peak. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

structure Sample (g : Geometry) (h : ℝ) (V f : Field) {L : ℝ} (b : Bounds L)
    (y S : ℝ) : Prop where
  reg : ModePeak.Regular g h V f b
  nz : S ≠ 0
  value : ∀ q : Pt, q.2 ∈ core g h →
    |S * g.tubeField h f q| ≤ exp (L*(|q.1-y|/h)+b.a*(b.B-|q.2|))

lemma sample {T : Line} {m : ℝ} (hr : ModePeak.Regular g h V f b)
    (u : Scale T L) (e : Peak g h f b.a T m p) (hp : |p.2| ≤ b.B) :
    Sample g h V f b p.1 (height g h f p)⁻¹ := by
  refine ⟨hr,inv_ne_zero (abs_pos.mp e.positive),?_⟩
  intro q hq
  apply divide e.positive
  have hh := hr.step.pos
  apply (e.local_bound (z:=q) (t:=|q.1-p.1|/h) hq hh u b.Lpos
    (mul_div_cancel₀ _ hh.ne').symm.le).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hp le_rfl) b.apos.le))) e.positive.le

namespace Sample
variable (v : Sample g h V f b y S)
include v

lemma amp (hq : q.2 ∈ core g h) (ht : |q.1-y| ≤ h*A) :
    |S * g.tubeField h f q| ≤ exp (L*A + b.a*(b.B-|q.2|)) :=
  (v.value q hq).trans (exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_left ((div_le_iff₀' v.reg.step.pos).mpr ht) b.Lpos.le) le_rfl))

lemma force (hq : q ∈ cover g h) (ht : |q.1-y| ≤ h*A) :
    |S * TubeLap.op h V f (chart g h q)| ≤ b.K * exp (L*(A+1)+b.a*(b.B-|q.2|)) := by
  let H := exp (L*(A+1)+b.a*b.B)
  have hS := abs_pos.mpr v.nz
  have he : WindowBound g h f q.1 (H / |S|) := by
    intro z hz r hr
    have hs : r ∈ core g h := (ReflectLift.band_bound v.reg.step.pos hr).trans v.reg.step.window
    have hy : |z-y| ≤ h*(A+1) := by
      rw [abs_le]
      constructor <;> linarith only [hz.1,hz.2,abs_le.mp ht,v.reg.step.pos]
    rw [le_div_iff₀' hS,← abs_mul]
    apply (v.amp (q:=(z,r)) hs hy).trans
    exact exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_self _ (abs_nonneg _)) b.apos.le))
  have ht' := v.reg.source q hq _ (div_pos (exp_pos _) hS) he
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left ht' hS.le).trans_eq
  rw [show L*(A+1)+b.a*(b.B-|q.2|) = (L*(A+1)+b.a*b.B) + -b.a*|q.2| by ring,
    exp_add (L*(A+1)+b.a*b.B)]
  field_simp

end Sample

end Tangential.ModeChart
