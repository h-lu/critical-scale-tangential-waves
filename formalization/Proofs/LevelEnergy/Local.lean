module
public import Proofs.LevelMode.Reduction
public import Proofs.GrowthWeight.Section
public import Proofs.Transverse.Energy

/-! Admissible tangential cutoffs of fields with a continuous first jet. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

lemma mul_test (hf : OnStrips f) (hp : compactLine p) :
    Test (transverse p*f) :=
  ⟨cut_mem hf hp,(compactZ hp _).supp⟩

lemma cut_form (hf : ContDiff ℝ 1 f) (hu : localForm (jet f)) (hp : compactLine p) :
    CellForm none (jet (transverse p*f)) := by
  have ht : ContDiff ℝ 1 (transverse p) := (hp.1.of_le (by simp)).comp contDiff_snd
  have hw : OnStrips (normalWeight*f) := fun T hT => (confined_iff.mp (hu T hT).2).2
  have hd := hf.differentiable one_ne_zero
  refine ⟨jet_weak (ht.mul hf),?_,trivial⟩
  rw [region,confined_iff]
  simp only [SquareJet,jet,Measure.restrict_univ,Transverse.dx_cut hd hp,
    Transverse.dy_cut hd hp,mul_left_comm normalWeight (transverse p)]
  exact ⟨⟨cut_mem (val hu) hp,cut_mem (fst hu) hp,(cut_mem (val hu) hp.der).add
    (cut_mem (snd hu) hp)⟩,cut_mem hw hp⟩

lemma normal_test (hf : Continuous f) (hs : CompactZ f) (hp : compactLine p) :
    Test (liftLine p*f) :=
  Test.compact ((hp.1.continuous.comp continuous_fst).mul hf) (compact_x hs hp)

lemma normal_dx (hf : ContDiff ℝ 1 f) (hp : compactLine p) :
    dx (liftLine p*f) = liftLine (deriv p)*f + liftLine p*dx f := by
  rw [dx_mul ((contDiff_line hp.1).differentiable (by simp))
    (hf.differentiable one_ne_zero),dx_line]

lemma normal_dy (hf : ContDiff ℝ 1 f) (hp : compactLine p) :
    dy (liftLine p*f) = liftLine p*dy f := by
  rw [dy_mul ((contDiff_line hp.1).differentiable (by simp))
    (hf.differentiable one_ne_zero),dy_line,zero_mul,zero_add]

end Tangential.LevelEnergy
