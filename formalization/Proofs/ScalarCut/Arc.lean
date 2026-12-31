module
public import Proofs.ScalarCut.Region

/-! Restriction to a nodal arc preserves the full weak jet and the indicated normal moment. -/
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

variable {i j : ℕ}


structure Arc (T : ℝ) (q : Line) where
  l : ℝ
  r : ℝ
  lo : 0 ≤ l
  hi : r < T
  lt : l < r
  left : q l = 0
  right : q r = 0

namespace Arc
variable (a : Arc g.ell q) (b : Setup g h R) (hq : Scalar g.ell q)

def segment (d : Arc T q) := Ioo d.l d.r
def area (_b : Setup g h R) (a : Arc g.ell q) :=
  piece g h a.l a.r (LevelPure.lift g h R q)

def cut (b : Setup g h R) (a : Arc g.ell q) :=
  Nodal.part (area b a) (LevelPure.lift g h R q)

include hq

lemma valid : Nodal.Side (area b a) (LevelPure.lift g h R q) :=
  side b hq a.left a.right

lemma form : HOne g.Ω (cut b a) := by
  have hh := (weak_iff isOpen_univ).mp (a.valid b hq).weak
  have h₁ : WeakJet g.Ω (cut b a) :=
    (weak_iff b.geo.isOpen).mpr ⟨hh.1.mono (subset_univ _),hh.2.mono (subset_univ _)⟩
  have hs := (a.valid b hq).opened.measurableSet.nullMeasurableSet (μ:=μ g.Ω)
  obtain ⟨hf,hx,hy⟩ := (LevelPure.pure b hq).1.2
  exact ⟨h₁,hf.indicator hs,hx.indicator hs,hy.indicator hs⟩

lemma panel_value (hz : z ∈ panel g h) :
    (cut b a).1 (chart g h z) = a.segment.indicator q z.1 * R z := by
  let f := LevelPure.lift g h R q
  change (area b a).indicator f (chart g h z) = _
  by_cases ht : z.1 ∈ a.segment
  · rw [indicator_of_mem ht]
    have he : f (chart g h z) = q z.1 * R z := lift_eq b hq (panel_subset hz)
    by_cases hv : f (chart g h z) = 0
    · rw [indicator_apply_eq_zero.mpr (fun _ => hv),← he,hv]
    have hx : chart g h z ∈ area b a := ⟨(on_panel b.toTube a.lo a.hi.le hz).mpr ht,hv⟩
    exact (indicator_of_mem hx f).trans he
  have hh : chart g h z ∉ area b a :=
    fun hx => ht ((on_panel b.toTube a.lo a.hi.le hz).mp hx.1)
  rw [indicator_of_notMem hh,indicator_of_notMem ht,zero_mul]

lemma moment (ht : t ∈ Ico 0 g.ell) :
    g.projected h R (cut b a).1 t = a.segment.indicator q t := by
  refine Eq.trans ?_ (show a.segment.indicator q t * g.sectionPair h R R t =
    a.segment.indicator q t by rw [b.unit,mul_one])
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs
  have hr := a.panel_value b hq (z:=(t,s)) ⟨ht,hs⟩
  change (cut b a).1 (chart g h (t,s)) * R (t,s) / factor g h (t,s) = _
  rw [hr,Reflection.inner]
  ring

end Arc

end Tangential.ScalarCut
