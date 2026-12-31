module
public import Proofs.GrowingAngle.Plane

/-! The Gaussian observation of the translation is the oriented moving coordinate, including its derivative. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAngle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingCone Data
open GrowingExclude

variable {V R U D w : Field} {c : Cells} {ν z : ℝ} {u : Jet}

lemma observe_axis (h : Good R) (z : ℝ) :
    HasDerivAt (observe R) (observe (dy R) z) z ∧ RapidLine (row R z) := by
  obtain ⟨f,hf,he⟩ := h z
  have hr : Reg 0 1 f := Rates.Higher.map (fun _ h => h.tilt le_rfl) (hf 1)
  have hh : observe R =ᶠ[𝓝 z] observe f := by
    filter_upwards [he] with t ht
    simp only [observe,dot,row,ht]
  have hd : observe (dy R) z = observe (dy f) z := by
    simp only [observe,dot,row,he.y.self_of_nhds]
  have hx : row R z = row f z := funext he.self_of_nhds
  rw [hd,hx]
  exact ⟨(observe_deriv hr z).congr_of_eventuallyEq hh,(Control.of_higher hr).slice z⟩

lemma axis_pos (a : Translation V R U) (z : ℝ) : 0 < observe R z :=
  (observe_axis a.axis z).2.dot_pos (fun s => a.frame.pos (s,z))

lemma factor (a : Translation V R U) :
    observe U = observe R * proj R U := by
  ext t
  have he (s : ℝ) : U (s,t) = proj R U t * R (s,t) := a.aligned _
  change (∫ s, U (s,t) * eGauss s) = observe R t * proj R U t
  simp only [observe,row,dot,he,mul_assoc,integral_const_mul]
  ring

lemma translation_data (a : Translation V R U) (k : Solution c w ν U) (z : ℝ) :
    sectionData U z = (observe R z * proj R U z,
      observe R z * deriv (proj R U) z + deriv (observe R) z * proj R U z) := by
  have hd := (observe_axis a.axis z).1
  have hu := (observe_deriv (k.reg 1) z).deriv
  rw [factor a] at hu
  have ht := hd.mul ((a.signed.differentiable (by simp)) z).hasDerivAt
  rw [Data.data_eq,← hu,ht.deriv,hd.deriv,factor a,Pi.mul_apply]
  congr 1; ring

lemma translation_match (a : Translation V R U) (k : Solution c w ν U) (b z : ℝ) :
    oriented R (b • U) z = sectionData (b • U) z := by
  rw [oriented,scale_data,translation_data a k,data_translation a]
  change (observe R z * (b * proj R U z),
      observe R z * (b * deriv (proj R U) z) + deriv (observe R) z * (b * proj R U z)) = _
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma area_oriented (a : Translation V R U) (k : Solution c w ν U)
    (h : Reduced V R 1 u) (r : Realizes V R 1 u D) (z : ℝ) :
    area (sectionData U z) (oriented R D z) = observe R z ^ 2 * bracket R U 1 u z := by
  rw [oriented,translation_data a k,r.data_eq h]
  change area _ (observe R z * coordM u R z,
      observe R z * momentum R 1 u z + deriv (observe R) z * coordM u R z) = _
  simp only [area,bracket]
  ring

end Tangential.GrowingAngle

