module
public import Proofs.ScalarIndex.Bound
public import Proofs.Nodal.Weak

/-! Open subsets of the physical tube cut out between two arclength zeros. -/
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


def region (g : Geometry) (h l r : ℝ) :=
  chart g h '' (Ioo l r ×ˢ normalSet g h)

def piece (g : Geometry) (h l r : ℝ) (f : Field) :=
  region g h l r ∩ {x | f x ≠ 0}

lemma opened (b : Tube g h) (l r : ℝ) : IsOpen (region g h l r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨G,hG,he,ht⟩ := inverse_chart b (p:=p) hp.2
  have hh : G (chart g h p) ∈ Ioo l r ×ˢ normalSet g h := he.symm ▸ hp
  filter_upwards [ht,hG.continuousAt ((isOpen_Ioo.prod normal_open).mem_nhds hh)] with x hx hy
  exact ⟨G x,hy,hx.2⟩

lemma on_panel (b : Tube g h) (hl : 0 ≤ l) (hr : r ≤ g.ell) (hz : z ∈ panel g h) :
    chart g h z ∈ region g h l r ↔ z.1 ∈ Ioo l r := by
  refine ⟨?_,fun ht => ⟨z,⟨ht,hz.2⟩,rfl⟩⟩
  rintro ⟨p,hp,he⟩
  have hh : p ∈ panel g h := ⟨⟨hl.trans hp.1.1.le,hp.1.2.trans_le hr⟩,hp.2⟩
  exact b.inj hh hz he ▸ hp.1

lemma lift_eq (b : Setup g h R) (hq : Scalar g.ell q) (hz : z ∈ cover g h) :
    LevelPure.lift g h R q (chart g h z) = q z.1 * R z :=
  (hq.test (TubeLap.base b)).pull b hz

lemma closure_subset (b : Setup g h R) (hq : Scalar g.ell q) (l r : ℝ) :
    closure (piece g h l r (LevelPure.lift g h R q)) ⊆
      chart g h '' (Icc l r ×ˢ band h) := by
  refine closure_minimal ?_
    (((isCompact_Icc.prod isCompact_Icc).image (chart_smooth b.geo h).continuous).isClosed)
  rintro _ ⟨⟨p,hp,rfl⟩,hn⟩
  refine ⟨p,⟨Ioo_subset_Icc_self hp.1,Classical.byContradiction fun he => hn ?_⟩,rfl⟩
  rw [lift_eq b hq (show p ∈ cover g h from hp.2),zero_off b he,mul_zero]

lemma side (b : Setup g h R) (hq : Scalar g.ell q) (hl : q l = 0) (hr : q r = 0) :
    Nodal.Side (piece g h l r (LevelPure.lift g h R q)) (LevelPure.lift g h R q) := by
  have hs : ContDiff ℝ 1 (LevelPure.lift g h R q) :=
    ((hq.test (TubeLap.base b)).physical b).1.of_le (by simp)
  have ho : IsOpen (piece g h l r (LevelPure.lift g h R q)) :=
    (opened b.toTube l r).inter (isOpen_ne_fun hs.continuous continuous_const)
  refine ⟨hs,ho,fun x hx => ?_,fun _ hm => hm.2⟩
  obtain ⟨p,hp,rfl⟩ := closure_subset b hq l r hx.1
  have hz : p ∈ cover g h := band_in b hp.2
  by_contra he
  apply hx.2
  rw [ho.interior_eq]
  refine ⟨⟨p,⟨⟨?_,?_⟩,hz⟩,rfl⟩,he⟩
  · refine hp.1.1.lt_of_ne fun h => he ?_
    rw [lift_eq b hq hz,← h,hl,zero_mul]
  · refine hp.1.2.lt_of_ne fun h => he ?_
    rw [lift_eq b hq hz,h,hr,zero_mul]

end Tangential.ScalarCut
