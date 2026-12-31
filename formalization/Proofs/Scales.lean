module
public import Waves.Domain

/-! The original physical scale, (1.1) and (1.6). -/
public noncomputable section
namespace Tangential
open _root_.Tangential.Geometry

lemma hOf_pos {ε : ℝ} (h : 0 < ε) : 0 < hOf ε := Real.rpow_pos_of_pos h _

lemma cube_hOf {ε : ℝ} (h : 0 ≤ ε) : hOf ε ^ 3 = ε ^ 2 := by
  unfold hOf
  rw [← Real.rpow_mul_natCast h]
  norm_num

namespace Support
theorem scales (g : Geometry) (ε : ℝ) (positive : 0 < ε) :
    let h := hOf ε
    0 < h ∧ h^3 = ε^2 ∧ (∀ u, g.DiffusionSolution ε u ↔ g.Solution h u) ∧
      ∀ u v x, g.physicalLinearization h u v x =
        -(ε^2)*lap v x + 2*(u x - g.p x)*v x := by
  have hp := hOf_pos positive
  have he := cube_hOf positive.le
  refine ⟨hp, he, ?_, ?_⟩
  · intro u
    simp only [DiffusionSolution, Solution, positive, hp, he]
  · intro u v x
    dsimp only [physicalLinearization, P, potential]
    rw [← he]
    field_simp
end Support

end Tangential
