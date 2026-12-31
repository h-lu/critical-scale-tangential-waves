module
public import Proofs.ScalarCut.Alive

/-! A nonzero nodal combination cannot be a full marked eigenvector. -/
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


lemma vanish_trace (x : space b) (he : ¬ 0 < ‖injection b 0 x‖^2) : trace b x = 0 := by
  have hz : first b x = 0 := by
    by_contra hn
    exact he ((add_pos_of_pos_of_nonneg
      (mul_pos (weights zero_mem).1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))
      (mul_nonneg (weights zero_mem).2 (sq_nonneg _))).trans_eq (PairSpace.square zero_mem x).symm)
  change LevelAxis.trace b (first b x) = 0
  rw [hz,map_zero]

lemma impossible (P : Chain g.ell q n) (hq : Turns.Loop g.ell (Turns.data h q))
    {w : Fin n → ℝ} (hw : w ≠ 0) (hc : Continuous q)
    (hm : Marking g c ξ h u R 0 a)
    (he : PairSpace.Eigen b S 0 a x)
    (ht : ⇑(trace b x) =ᵐ[LevelAxis.Y g] sum P w) : False := by
  by_cases hp : 0 < ‖injection b 0 x‖^2
  · obtain ⟨f,hf,hr,hk⟩ := hm _ (((chosen x).mode S zero_mem).mpr ⟨hp,he⟩)
    have hh := TraceTurn.loop b hf hk
    have hd : g.pData h R f 0 = Turns.data h (g.projected h R f) := by
      funext y
      simp [Geometry.pData,Turns.data]
    rw [hd] at hh
    apply dead P w (TubeSource.projected_smooth b (TubeLap.base b) hf).continuous hh.nz
    have hr' : g.projected h R f =ᵐ[LevelAxis.Y g] g.projected h R (PairSpace.pair x).1.1 :=
      ae_restrict_of_ae (TubeSource.projected_ae b hr (TubeLap.base b))
    exact hr'.trans ((LevelAxis.trace_rep b (chosen x).first).symm.trans ht)
  exact independent P hc hq.nz hw (ht.symm.trans
    (by rw [vanish_trace x hp]; exact Lp.coeFn_zero ..))

end Tangential.ScalarCut
