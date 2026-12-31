module
public import Proofs.TubeSource.Graph

/-! Elimination of the second component against first jets smooth in the interior. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

variable {x y z t : graph g.Ω} {i j : Jet} {s : Double}

lemma component_test (b : Setup g h R) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    testOn g.Ω (component g h R f) :=
  ((TubeMoment.projected b hf).test (TubeLap.base b)).physical b

lemma reduce (S : Wall.System g h u) (b : TubeWeak.State g h R (pot g h u a) η w)
    (hw : g.reflectedMode h u R η a w) (hx : Rep x w.1)
    (hz : Rep z v) (hs : ContDiffOn ℝ ∞ v.1 g.Ω) :
    bil S a x z = ∫ p in g.Ω, v.1 p * driver g h R (pot g h u a) η w.1.1 p := by
  obtain ⟨y,hy⟩ := encode b.domain.2.1
  have hp := part_test b
  have ht := component_test b.setup hs
  obtain ⟨p,hp'⟩ := encode (test_form S.dom.opened ⟨_,hp⟩)
  obtain ⟨t,ht'⟩ := encode (test_form S.dom.opened ⟨_,ht⟩)
  have hr := lifted b.setup hz.form (hs.of_le (by simp))
  have he := mode_pair S hw hr hx hy hz (diff_rep ht' hz)
  have hh := eliminate S he (identify b hx hy hp')
  have h₁ : bil S a z p = TubeWeak.eval g h (pot g h u a) v.1 (part g h R w.1.1) :=
    green S hz hp' hp a
  have h₂ : bil S a y t = TubeWeak.eval g h (pot g h u a) w.2.1 (component g h R v.1) :=
    green S hy ht' ht a
  rw [hh,h₁,h₂,eval_driver b S rfl hz.form.2.1 hs]

lemma bil_eq (S : Wall.System g h u) (hx : Rep x w.1) (hz : Rep z v) (a : ℝ) :
    bil S a x z = h^2 * (⟪X g.Ω x,X g.Ω z⟫ + ⟪Y g.Ω x,Y g.Ω z⟫) +
      (∫ p in g.Ω, (g.potential h u * w.1.1) p * v.1 p) -
      a * ∫ p in g.Ω, w.1.1 p * v.1 p := by
  rw [bil,S.components,inner_eq (S.coeff hx.val) hz.val,inner_eq hx.val hz.val]
  ring

def force (h : ℝ) (V A f : Field) : Field := (h^2)⁻¹ • (A - V*f)

lemma pot_smooth (S : Wall.System g h u) (a : ℝ) : ContDiffOn ℝ ∞ (pot g h u a) g.closed :=
  S.smooth.sub contDiffOn_const

lemma force_l2 (S : Wall.System g h u) (a : ℝ) (hx : Rep x v)
    {A : Field} (ha : ContDiffOn ℝ ∞ A g.closed) :
    L g.Ω (force h (pot g h u a) A v.1) := by
  have hm : L g.Ω (g.potential h u * v.1) := (Lp.memLp _).ae_eq (S.coeff hx.val)
  have he : pot g h u a * v.1 = g.potential h u * v.1 - a • v.1 := by
    ext p
    exact sub_mul _ _ _
  rw [force,he]
  exact ((S.dom.mass ha.continuousOn).sub (hm.sub (hx.form.2.1.const_smul a))).const_smul _

end Tangential.TubeSource
