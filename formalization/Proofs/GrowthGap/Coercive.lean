module
public import Proofs.GrowthGap.Center

/-! A uniform transverse inequality including the full squared moving moment at all nonconstant profiles. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {W R : Field} {d a ε : ℝ} {v : Jet}

lemma penalty_bound (hv : CellForm none v) (hR : Good R)
    (hm : compactLine (proj (dy R) v.1)) (hs : ∀ z, size (dy R) z ≤ ε) :
    penalty R v.1 ≤ ε^2 * sqMass univ v.1 := by
  have hi := hv.int_mass
  rw [region,IntegrableOn,Measure.restrict_univ] at hi
  have hp : Integrable (fun z => proj (dy R) v.1 z ^ 2) :=
    (hm.1.continuous.memLp_of_hasCompactSupport hm.2 (p:=2)).integrable_sq
  rw [penalty,sqMass,Measure.restrict_univ]
  erw [integral_prod_symm _ hi,← integral_const_mul]
  refine integral_mono_ae hp (hi.integral_prod_right.const_mul _) ?_
  filter_upwards [Inertia.plane_slices hv] with z hz
  change _ ≤ ε^2 * (∫ s, v.1 (s,z)^2)
  rw [← size_sq,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((proj_bound (hR.y.slice z) hz).trans
    (mul_le_mul_of_nonneg_right (hs z) (size_nonneg _ _))) 2

lemma decrease (h : Coercive c W R a) (hd : d ≤ a) : Coercive c W R d := by
  intro v hv ho hm
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hd
    (show 0 ≤ sqMass univ v.1 from integral_nonneg fun _ => sq_nonneg _)) _).trans (h v hv ho hm)

theorem global (hc : c.Planar) : ∃ d > 0, ∀ W R, PositiveCell c.upper W →
    Varies W → Direction c W R → Coercive c W R d := by
  obtain ⟨a,ha,hg⟩ := WholeGap.orthogonal hc
  obtain ⟨δ,hδ,hs⟩ := slow hc (sqrt_pos.mpr (show 0 < a/8 by positivity))
  obtain ⟨b,hb,hh⟩ := away hc hδ
  refine ⟨min b (a/2),lt_min hb (half_pos ha),fun W R hw hv hr => ?_⟩
  rcases le_or_gt (c.stress W 0) (c.HStar-δ) with ht|ht
  · exact decrease (hh _ _ hw hv hr ht) (min_le_left ..)
  have hu := (hc.1.matched_iff _).mpr (.inr hw)
  apply decrease _ (min_le_right ..)
  intro v h ho hm
  have hp := penalty_bound h (good_direction hc.1 hw hv hr) hm (hs W R hu hv hr ht)
  rw [sq_sqrt (by positivity)] at hp
  linarith only [hp,hg W R hu hr v h ho]

end Tangential.GrowthGap

