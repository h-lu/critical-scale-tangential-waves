module
public import Proofs.LevelAxis.Minimum

/-! Minimization on the kernel and polarization in the original jet variables. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

variable {g : Geometry} {h a y : ℝ} {R f u : Field} {w : Double} {v : Jet}
  {x : graph g.Ω}

variable (b : Setup g h R)

variable (S : Wall.System g h u)

lemma constrained {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
    {L : E →L[ℝ] F} {x : E} {d : ℝ} (D : Submodule ℝ E) [CompleteSpace D]
    (hb : IsCoercive B) (hs : ∀ x y, B x y = B y x) (hc : IsCompactOperator L)
    (hx : x ∈ D) (ht : B x x < d * ‖L x‖^2) :
    ∃ κ : ℝ, κ < d ∧ ∃ z ∈ D, L z ≠ 0 ∧ ∀ v ∈ D, B z v = κ * ⟪L z,L v⟫ := by
  let A : D →L[ℝ] D →L[ℝ] ℝ := ((B.comp D.subtypeL).flip.comp D.subtypeL).flip
  have ha : IsCoercive A := by
    obtain ⟨k,hk,hu⟩ := hb
    exact ⟨k,hk,fun v => hu v.val⟩
  obtain ⟨κ,hκ,p,hp,he⟩ := attain (L:=L.comp D.subtypeL) (x:=⟨x,hx⟩) (d:=d) ha
    (fun p q => hs p q) (hc.comp_clm D.subtypeL) ht
  exact ⟨κ,hκ,p.val,p.property,hp,fun v hv => he ⟨v,hv⟩⟩

def Restricted (g : Geometry) (h : ℝ) (u R : Field) (a : ℝ) (v : Jet) :=
  Anti g h R v ∧ 0 < g.mass v ∧ ∀ t, Anti g h R t →
    TubeWeak.power g h u a (t+v) = TubeWeak.power g h u a t + TubeWeak.power g h u a v

include b S in
lemma minimum (hf : ¬ AntiNonneg g h u R) :
    ∃ a : ℝ, a < 0 ∧ ∃ v, Restricted g h u R a v := by
  unfold AntiNonneg at hf
  push Not at hf
  obtain ⟨v,hv,hn⟩ := hf
  obtain ⟨x,hx⟩ := encode hv.1
  have ht : S.B x x < S.offset * ‖J g.Ω x‖^2 := by
    rw [S.diagonal hx,hx.mass]
    exact add_lt_of_neg_left _ hn
  obtain ⟨κ,hκ,p,hm,hp,he⟩ := constrained (space b) S.coercive S.symm
    S.dom.compact_mass ((iff_mem b hx).mp hv) ht
  have hr := represents p
  refine ⟨κ-S.offset,sub_neg.mpr hκ,rep p,(iff_mem b hr).mpr hm,?_,?_⟩
  · change 0 < sqMass g.Ω (rep p).1
    rw [← hr.mass]
    exact sq_pos_of_pos (norm_pos_iff.mpr hp)
  intro t ht
  obtain ⟨y,hy⟩ := encode ht.1
  have hh : S.B p y = κ * ⟪J g.Ω p,J g.Ω y⟫ := he y ((iff_mem b hy).mp ht)
  rw [TubeWeak.polar S hr hy,hh,sub_add_cancel,sub_self,mul_zero,add_zero]

end Tangential.LevelAxis
