module
public import Proofs.PowerAxis.Coefficients

/-! The physical potential shift contributes the Jacobian-weighted normal moment. -/
@[expose] public noncomputable section
namespace Tangential.PowerAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}


open ModeScale

lemma split (b : Reflection.Setup g h R) (hu : g.Solution h u) (k z : ℝ) :
    LevelPower.potential g h (TubeWeak.pot g h u (-k)) R z =
      LevelPower.potential g h (TubeWeak.pot g h u 0) R z +
      k*g.sectionPair h R (LevelPure.weight g h R) z := by
  have hs : ContDiffOn ℝ ∞ (TubeWeak.pot g h u 0) g.Ω := by
    unfold TubeWeak.pot
    simpa only [sub_zero] using ((hu.potential_smooth b.geo).mono subset_closure)
  have hd := (TubeLap.base b).action b hs
  have he := TubeWeak.linear b.geo (b.fiber z) (b.fiber z) (TubeWeak.on_line b hd z)
    (TubeWeak.on_line b (LevelPure.profile b) z) 0 1 k
    (φ:=TubeLap.D g h (TubeWeak.pot g h u (-k)) R) (fun s => by
      unfold TubeLap.D TubeWeak.pot LevelPure.weight
      ring)
  simpa only [zero_mul,one_mul,zero_add] using! he

lemma alpha_eq (e : Focus g c) (n : ℕ) (z : ℝ) :
    alpha e n z = LevelPower.potential g (e.H n)
      (TubeWeak.pot g (e.H n) (e.U n) (-(e.C+1))) (e.F n)
      (atLine e.ρ (e.H n) (e.L n) z) := by
  let b := e.data.setup n
  have hs : ContDiffOn ℝ ∞ (TubeWeak.pot g (e.H n) (e.U n) 0) g.Ω := by
    unfold TubeWeak.pot
    simpa only [sub_zero] using
      (((e.data.solution n).potential_smooth b.geo).mono subset_closure)
  have h : proj (acting e n) (frame e n) z = _ :=
    scaled_pair b e.pos ((TubeLap.base b).action b hs) (e.L n) z (e.ρ^2)
  rw [alpha,h,mul_inv_cancel_left₀ (sq_pos_of_pos e.pos).ne',high_pair,split b (e.data.solution n)]
  rfl

lemma source_eq (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) (z : ℝ) :
    proj (high e n) (PowerFull.rawY P e n j) z =
      √e.ρ * e.Z n * g.projected (e.H n) (LevelPure.weight g (e.H n) (e.F n)) (e.Y n j)
        (atLine e.ρ (e.H n) (e.L n) z) := by
  rw [high_eq]
  have h := scalar_wave P (e.data.setup n) e.pos (LevelPure.profile (e.data.setup n))
    (e.L n) (√e.ρ)⁻¹ (e.Z n) (e.Y n j) z
  rw [normalized e.pos] at h
  exact h

end Tangential.PowerAxis
