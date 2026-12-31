module
public import Proofs.GrowthGap.Partition

/-! A strict weighted gap by combining the global estimate with the strong estimate between crests. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {θ q : Line} {W R f : Field} {c : Cells} {d l : ℝ}

lemma split_mass (hf : Regular f) (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) :
    sqMass univ (transverse (inside θ q)*f) + sqMass univ (transverse (outside θ q)*f) =
      sqMass univ (transverse q*f) := by
  obtain ⟨h1,h2⟩ := pieces hθ hq
  simp only [sqMass,Measure.restrict_univ]
  rw [← integral_add (GrowingSmooth.cut_mem hf.val h1).integrable_sq
    (GrowingSmooth.cut_mem hf.val h2).integrable_sq]
  exact integral_congr_ae (Eventually.of_forall fun x => split_sq θ q x.2 (f x))

lemma split_penalty (hm : ContDiff ℝ ∞ (proj (dy R) f))
    (hθ : ContDiff ℝ ∞ θ) (hq : compactLine q) :
    penalty R (transverse (inside θ q)*f) + penalty R (transverse (outside θ q)*f) =
      penalty R (transverse q*f) := by
  obtain ⟨h1,h2⟩ := pieces hθ hq
  unfold penalty
  rw [← integral_add (penalty_int (moment_cut hm h1)) (penalty_int (moment_cut hm h2))]
  simp only [proj_cut,Pi.mul_apply,split_sq]

theorem combine (hc : c.Lines) (hw : PositiveCell c.upper W)
    (h : Coercive c W R d) (hθ : ContDiff ℝ ∞ θ) (he : ∀ z, deriv θ z ^ 2 ≤ d/2)
    (hs : ∀ z, sin (θ z) ≠ 0 → Remote c W R (d+l^2) z) :
    GapTest c W R (d/2) (fun z => l * sin (θ z)) := by
  intro f hf ho hm q hq
  obtain ⟨h1,h2⟩ := pieces hθ hq
  have hi := h _ (hf.cut h1) (ortho_cut ho _) (moment_cut hm h1)
  have hj := integrate hc hw hf ho hm h2 (fun z hz => hs z (left_ne_zero_of_mul hz))
  have hk := split_Q hc hw hf hθ hq he
  have hx : (∫ z, (l*sin (θ z)*q z*size f z)^2) =
      l^2 * sqMass univ (transverse (outside θ q)*f) := by
    rw [cut_mass hf h2,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by unfold outside; ring)
  change d * sqMass univ (transverse (inside θ q)*f) + 4*penalty R (transverse (inside θ q)*f) ≤ _ at hi
  rw [hx]
  have hl := split_mass hf hθ hq
  have hp := split_penalty hm hθ hq
  linarith only [hi,hj,hk,congrArg (d*·) hl,hp]

end Tangential.GrowthGap

