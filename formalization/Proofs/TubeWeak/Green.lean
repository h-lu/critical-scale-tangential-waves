module
public import Proofs.TubeWeak.Polar

/-! Green identity against compact physical tests for the two terms of the reflected form. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

variable (S : Wall.System g h u)
include S

lemma op_l2 (ht : testOn g.Ω φ) (a : ℝ) : L g.Ω (op h (pot g h u a) φ) := by
  have hl := ((dx_smooth (dx_smooth ht.1)).continuous.add
    (dy_smooth (dy_smooth ht.1)).continuous)
  exact S.dom.mass ((continuousOn_const.mul hl.continuousOn).add
    ((S.smooth.continuousOn.sub continuousOn_const).mul ht.1.continuous.continuousOn))

lemma green {x y : graph g.Ω} (hx : Rep x v) (hy : Rep y (jet φ))
    (ht : testOn g.Ω φ) (a : ℝ) :
    S.B x y - (a+S.offset)*⟪J g.Ω x,J g.Ω y⟫ = eval g h (pot g h u a) v.1 φ := by
  have hi := (lap_int hx.form.2.1 ht).const_mul (-(h^2))
  have hv : Integrable (fun p => (g.potential h u * v.1) p * φ p) (μ g.Ω) :=
    ((Lp.memLp _).ae_eq (S.coeff hx.val)).integrable_mul hy.form.2.1
  have hm : Integrable (fun p => v.1 p * φ p) (μ g.Ω) := hx.form.2.1.integrable_mul hy.form.2.1
  have he : eval g h (pot g h u a) v.1 φ =
      -(h^2) * (∫ p in g.Ω, v.1 p * lap φ p) + (∫ p in g.Ω, (g.potential h u * v.1) p * φ p) -
        a * (∫ p in g.Ω, v.1 p * φ p) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add hi hv]
    erw [← integral_sub (hi.add hv) (hm.const_mul a)]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp only [op,pot,Pi.mul_apply,Pi.add_apply]; ring
  rw [S.components,grad_test hx hy ht,inner_eq (S.coeff hx.val) hy.val,
    inner_eq hx.val hy.val,he]
  change h^2 * _ + (∫ p in g.Ω, (g.potential h u * v.1) p * φ p) +
    S.offset * (∫ p in g.Ω, v.1 p * φ p) - (a+S.offset) * (∫ p in g.Ω, v.1 p * φ p) = _
  ring

lemma test_power (hv : HOne g.Ω v) (ht : testOn g.Ω φ) (a : ℝ) :
    power g h u a (jet φ + v) = power g h u a (jet φ) + power g h u a v +
      2 * eval g h (pot g h u a) v.1 φ := by
  obtain ⟨x,hx⟩ := encode hv
  obtain ⟨y,hy⟩ := encode (test_form S.dom.opened ⟨_,ht⟩)
  rw [polar S hx (show Rep y (jet φ) from hy),green S hx hy ht]

lemma paired_test (hw : g.reflectedMode h u R η a w)
    (ht : testOn g.Ω φ) (hs : testOn g.Ω ψ) (hd : g.reflectedD h R (jet φ,jet ψ)) :
    mean η (eval g h (pot g h u a) w.1.1 φ) (eval g h (pot g h u a) w.2.1 ψ) = 0 := by
  have h₁ := test_power S hw.1.1 ht a
  have h₂ := test_power S hw.1.2.1 hs a
  have he := hw.2.2 _ hd
  simp only [Geometry.reflectedForm,Geometry.reflectedMass,mean,
    Prod.fst_add,Prod.snd_add] at he
  unfold power at h₁ h₂
  unfold mean
  linarith only [he,h₁,h₂,congrArg (η * ·) h₁,congrArg (η * ·) h₂]

end Tangential.TubeWeak
