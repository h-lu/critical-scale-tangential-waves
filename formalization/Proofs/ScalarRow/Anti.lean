module
public import Proofs.ScalarRow.Ready

/-! The antisymmetric part of every eigenvector up to the given level has zero mass. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a k η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}


open DeformGap

lemma restrict (b : Setup g h R) (S : Wall.System g h u)
    (he : g.reflectedMode h u R 0 a w) (hp : 0 < g.mass (delta w.1 w.2)) :
    LevelAxis.Restricted g h u R a (delta w.1 w.2) := by
  refine ⟨anti b he.1,hp,fun z hz => ?_⟩
  have hh := he.2.2 (z,-z) hz
  change g.reflectedForm h u 0 ((z,-z)+w) - a*g.reflectedMass 0 ((z,-z)+w) =
    (g.reflectedForm h u 0 (z,-z) - a*g.reflectedMass 0 (z,-z)) +
    (g.reflectedForm h u 0 w - a*g.reflectedMass 0 w) at hh
  rw [add_comm (z,-z) w,blocks S (b.add he.1 hz),blocks S hz,blocks S he.1,
    map_add,LevelAxis.avg_zero,add_zero,LevelAxis.power_zero] at hh
  simp only [Prod.fst_add,Prod.snd_add,LevelAxis.del_add,LevelAxis.del] at hh
  rw [add_comm z]
  linarith only [hh]

lemma zero_projection (b : Setup g h R) (hm : Marking g c ξ h u R 0 a)
    (he : g.reflectedMode h u R 0 a (v,-v)) : False := by
  obtain ⟨f,hf,hr,hk⟩ := hm _ he
  have hz : g.projected h R f = 0 :=
    ((TubeSource.projected_smooth b (TubeLap.base b) hf).continuous.ae_eq_iff_eq
      volume continuous_zero).mp ((TubeSource.projected_ae b hr (TubeLap.base b)).trans
        (LevelAxis.vanishes b he.1))
  apply (hk 0).2.1
  simp [Geometry.pData,hz]

lemma extinct (b : Setup g h R) (S : Wall.System g h u)
    (k : Ready g c ξ h u R n) (ha : a ≤ path g h u R n 0)
    (he : g.reflectedMode h u R 0 a w) :
    g.mass (delta w.1 w.2) = 0 := by
  by_contra hn
  have hp : 0 < g.mass (delta w.1 w.2) := lt_of_le_of_ne (mass_sq_nonneg _ _) (Ne.symm hn)
  have hv := restrict b S he hp
  have hl : g.Q h u (delta w.1 w.2) = a * g.mass (delta w.1 w.2) :=
    sub_eq_zero.mp (LevelAxis.critical S hv)
  have ht : 0 ≤ a := nonneg_of_mul_nonneg_left
    ((k.nonneg _ hv.1).trans_eq hl) hp
  exact zero_projection b (k.lower a ht ha) (LevelAxis.lift b S hv)

end Tangential.ScalarRow
