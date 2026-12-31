module
public import Proofs.SectionJets.Uniform

/-! Conversion from mixed estimates to estimates for all words in the coordinate derivatives. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open SmoothLimit Wall.Blowup
variable {ι : Type*} {F : ι → Field} {c : Cells}

lemma ordered {P : (ι → Field) → Prop} (hf : ∀ n, ContDiff ℝ ∞ (F n))
    (h : ∀ i j, P (fun n => mixed (F n) i j)) (k : ℕ) : Higher P k F := by
  induction k generalizing F with
  | zero =>
    refine ⟨hf,?_⟩
    simpa only [mixed_eq,Function.iterate_zero_apply] using h 0 0
  | succ k ih =>
    refine ⟨ih hf h,ih (fun n => dx_smooth (hf n)) ?_,ih (fun n => dy_smooth (hf n)) ?_⟩
    · intro i j
      simpa only [derivatives_commute (hf _),derivatives_commute (dx_smooth (hf _)),
        Function.iterate_succ_apply] using h (i+1) j
    intro i j
    simpa only [mixed_eq,Function.iterate_succ_apply] using h i (j+1)

lemma high {R : ι → Field} (hc : c.Planar) (hr : ∀ n, Pick c (F n) (R n)) (k : ℕ) :
    Higher (Bound (-1)) k R := by
  refine ordered (fun n => ((hr n).regular hc.1).1) (fun i j => ?_) k
  obtain ⟨C,hC,hb⟩ := uniform hc i j
  exact ⟨C,hC,fun n => hb _ _ (hr n)⟩

lemma bounded {F R : ℕ → Field} (hc : c.Planar) (hr : ∀ n, Pick c (F n) (R n)) :
    SmoothLimit.Bounded R := by
  intro k
  refine (high hc hr k).map (fun f h K _ => ?_)
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,Eventually.of_forall fun n p _ => (hb n p).trans (Tail.unweight hC _)⟩

end Tangential.SectionJets
