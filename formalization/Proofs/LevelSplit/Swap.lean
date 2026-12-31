module
public import Proofs.ModeGaussian.Uniform
public import Proofs.ReflectLevel.Fixed
public import Proofs.DeformGap.Blocks

/-! Exchange of reflected components and their symmetric and antisymmetric parts. -/
@[expose] public noncomputable section
namespace Tangential.LevelSplit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h η a : ℝ} {u R : Field} {w : Double} {v t : Jet} {n : ℕ}

def Anti (g : Geometry) (h : ℝ) (R : Field) (v : Jet) := g.reflectedD h R (v,-v)
def Pure (g : Geometry) (h : ℝ) (R : Field) (v : Jet) := g.reflectedD h R (v,v)

variable (b : Setup g h R)
include b

lemma same_proj (hw : g.reflectedD h R w) :
    g.projected h R w.2.1 =ᵐ[volume] g.projected h R w.1.1 := by
  simpa only [TubeMoment.mirror_self b] using TubeMoment.back b hw (TubeLap.base b)

lemma swap (hw : g.reflectedD h R w) : g.reflectedD h R w.swap := by
  refine ⟨hw.2.1,hw.1,?_,?_⟩
  · filter_upwards [hw.2.2.1] with p hp
    exact neg_eq_iff_eq_neg.mp hp.symm
  · have he : ∀ᵐ p : Pt, g.projected h R w.2.1 p.1 = g.projected h R w.1.1 p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (same_proj b hw)
    filter_upwards [hw.2.2.2,ae_restrict_of_ae he] with p hp hq
    simp only [Prod.fst_swap,Prod.snd_swap,hq,hp,sub_sub_cancel]

lemma anti (hw : g.reflectedD h R w) : Anti g h R (DeformGap.delta w.1 w.2) := by
  have hsub : g.reflectedD h R (w-w.swap) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using b.add hw (Reflection.smul (swap b hw) (-1))
  have he : (DeformGap.delta w.1 w.2,-DeformGap.delta w.1 w.2) =
      (2:ℝ)⁻¹ • (w-w.swap) := by
    ext1
    · rfl
    · change -((2:ℝ)⁻¹ • (w.1-w.2)) = (2:ℝ)⁻¹ • (w.2-w.1)
      rw [← smul_neg,neg_sub]
  rw [Anti,he]
  exact Reflection.smul hsub (2:ℝ)⁻¹

lemma pure (hw : g.reflectedD h R w) :
    Pure g h R ((2:ℝ)⁻¹ • (w.1+w.2)) := by
  have he : ((2:ℝ)⁻¹ • (w.1+w.2),(2:ℝ)⁻¹ • (w.1+w.2)) =
      (2:ℝ)⁻¹ • (w+w.swap) := by
    ext1
    · rfl
    · exact congrArg ((2:ℝ)⁻¹ • ·) (add_comm _ _)
  rw [Pure,he]
  exact Reflection.smul (b.add hw (swap b hw)) (2:ℝ)⁻¹

end Tangential.LevelSplit
