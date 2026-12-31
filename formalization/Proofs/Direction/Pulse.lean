module
public import Proofs.Direction.Length

/-! The positive unit tangential direction on the whole pulse, including the two tails. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {c : Cells}

lemma unit_pulse (hc : c.Lines) (hq : c.PulseStatement) : ∃ R, UnitFrame c.Q R := by
  have hh := (hq.2.1 c.Q).mpr rfl
  obtain ⟨hw,hd⟩ := (hq.1 c.Q).mp hh.1
  have he := hq.2.2.1
  have hn := hq.2.2.2.1
  have hf : SmoothRapid c.Q := hw.higher hc.isUpper
  have hs (z : ℝ) : Simple (dy c.Q) z := by
    rcases lt_trichotomy z 0 with hz|rfl|hz
    · apply Or.inl
      refine Signed.of_pos (fun s => ?_)
      have hl := hn s (-z) (neg_pos.mpr hz)
      rw [he.odd (hf.smooth.differentiable (by simp))] at hl
      exact neg_neg_iff_pos.mp hl
    · exact simple_center hc.isUpper (Or.inr hh)
    exact Or.inl (Signed.of_neg fun s => hn s z hz)
  obtain ⟨R,hR⟩ := frame_exists hf.y hs
  have ha := hR.atlas hf.y
  refine ⟨R,hR,ha.smooth,?_⟩
  obtain ⟨A,hA⟩ := far_length hc hw hd he
  let S := {z : ℝ | A ≤ |z|}
  have hp := Tail.proj_pos hc hw
  have hδ := half_pos hc.mu_pos
  have hs' : DecayOn S R :=
    (projected_scaled hc hw he S).normalize hf.y ha.smooth (fun z _ => hp z) hδ hA
      (fun z hz => hR.ordinary hf.y (Real.sqrt_pos.mp ((mul_pos hδ (hp z)).trans_le (hA z hz))))
  apply (hs'.union (ha.decay (isCompact_Icc (a := -A) (b := A)))).mono
  intro z _
  exact (le_or_gt A |z|).imp id (fun h => abs_le.mp h.le)

end Tangential.Deformation

