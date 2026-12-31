module
public import Proofs.GrowingAngle.Translation

/-! A signed determinant separates both data vectors from the same line, with equality treated by the translation formula. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAngle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingCone Data

variable {V R U D w : Field} {c : Cells} {ν z : ℝ} {u : Jet}

lemma nonzero (a : Translation V R U) (k : Solution c w ν U) (t : ℝ) :
    sectionData U t ≠ 0 := by
  intro he
  have hn := a.frame
  rw [k.unique he] at hn
  exact hn.nonzero

lemma independent (a : Translation V R U) (k : Solution c w ν U) (f : Solution c w ν D)
    (hn : ¬∃ b : ℝ, D = b • U) (t : ℝ) :
    area (sectionData U t) (sectionData D t) ≠ 0 := by
  intro hh
  obtain ⟨b,hb⟩ := multiple (nonzero a k t) hh
  exact hn ⟨b,f.recover k b t hb⟩

lemma at_peak (a : Translation V R U) (k : Solution c w ν U) (f : Solution c w ν D)
    (h : Reduced V R 1 u) (r : Realizes V R 1 u D)
    (hz : proj R U z = 0) (hb : bracket R U 1 u z ≠ 0) :
    0 < bracket R U 1 u z * area (sectionData U z) (sectionData D z) := by
  have he (s) : U (s,z) = 0 := by rw [a.aligned (s,z),hz,zero_mul]
  have hB : observe (dy U) z ≠ 0 := by
    intro h'
    apply nonzero a k z
    rw [Data.data_eq,observe_zero he,h']; rfl
  rw [GrowingSym.at_crest a hz h r] at hb ⊢
  have hp := peak f k he hB (neg_ne_zero.mp hb)
  simp only [area,Data.data_eq,observe_zero he,zero_mul,zero_sub,neg_mul_neg]
  exact hp

theorem homotopy (a : Translation V R U) (k : Solution c w ν U) (f : Solution c w ν D)
    (h : Reduced V R 1 u) (r : Realizes V R 1 u D) (hd : D ≠ 0)
    (hz : proj R U z = 0)
    (hk : bracket R U 1 u = 0 → ∃ b : ℝ, D = b • U) (t : ℝ) :
    Avoids (oriented R D t) (sectionData D t) := by
  by_cases hn : ∃ b : ℝ, D = b • U
  · obtain ⟨b,hb⟩ := hn
    rw [hb,translation_match a k]
    exact fixed fun he => hd (hb.trans ((k.scale b).unique he))
  have hb : bracket R U 1 u z ≠ 0 := fun he =>
    hn (hk (funext fun y => (constant h r a y z).trans he))
  let g := fun y => bracket R U 1 u z * area (sectionData U y) (sectionData D y)
  have hc : Continuous g := continuous_const.mul
    ((k.continuous.fst.mul f.continuous.snd).sub (k.continuous.snd.mul f.continuous.fst))
  have hh := positive hc (fun s => mul_ne_zero hb (independent a k f hn s)) (z:=z)
    (at_peak a k f h r hz hb) t
  apply avoids _ hh
  rw [area_oriented a k h r,constant h r a t z,mul_left_comm,← sq]
  exact mul_pos (sq_pos_of_pos (axis_pos a t)) (sq_pos_of_ne_zero hb)

end Tangential.GrowingAngle

