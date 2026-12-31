module
public import Proofs.ScalarCut.Arc

/-! Symmetric graph elements representing the nodal restrictions, with their exact traces. -/
@[expose] public noncomputable section
namespace Tangential.ScalarCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {l r T : ℝ} {z : Pt} {D : Set Pt}


structure Trial (b : Setup g h R) (a : Arc g.ell q) (x : space b) : Prop where
  sym : ScalarRow.Symmetric x
  rep : Rep (front b x) (Arc.cut b a)

variable {a : Arc g.ell q}

lemma Arc.exists_trial (b : Setup g h R) (a : Arc g.ell q) (hq : Scalar g.ell q) :
    ∃ x : space b, Trial b a x := by
  obtain ⟨w,hw⟩ := encode (a.form b hq)
  have hp : w ∈ LevelPure.space b := by
    change LevelPure.Fixed b w
    constructor
    · filter_upwards [LevelPure.outside_ae (P:=fun z => J g.Ω w z = (a.cut b).1 z) hw.val,
        ae_restrict_mem (outside_measurable b.geo)] with z hz hh
      rw [hz]
      exact indicator_apply_eq_zero.mpr fun _ =>
        off_tube b.toTube (not_lt.mpr hh.2)
    have h₁ := restrict_panel (b.toTube.pull
      (P:=fun z => J g.Ω w z = (a.cut b).1 z) hw.val)
    have h₂ := lift_first (g:=g) (h:=h) (P:=fun y => LevelAxis.trace b (J g.Ω w) y =
      g.projected h R (a.cut b).1 y) (LevelAxis.trace_rep b hw)
    filter_upwards [h₁,h₂,ae_restrict_mem panel_measurable] with z hz hv hm
    rw [hz,hv,a.moment b hq hm.1,a.panel_value b hq hm]
  obtain ⟨x,hx,hf⟩ := ScalarRow.diagonal b hp
  exact ⟨x,hx,hf.symm ▸ hw⟩

def trace (b : Setup g h R) := (LevelAxis.trace b).comp (first b)

lemma Trial.read (hx : Trial b a x) (hq : Scalar g.ell q) :
    ⇑(trace b x) =ᵐ[LevelAxis.Y g] a.segment.indicator q := by
  filter_upwards [LevelAxis.trace_rep b hx.rep,ae_restrict_mem measurableSet_Ico] with t ht hm
  exact ht.trans (a.moment b hq hm)

end Tangential.ScalarCut
