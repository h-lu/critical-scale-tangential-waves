module
public import Proofs.PhaseProjection.First

/-! The flux identity excludes a zero cosine column, including exactly on the axis. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

variable (d : PhaseBuild.Built g c A I)

lemma leading_flux (hp : p ∈ band g c) : PhaseLaw.flux (U d) (V₀ d) p = PhaseScalar.level p := by
  rw [U,V₀,d.coeff.expansion.profile,d.coeff.expansion.momentum]
  exact PhaseStep.first_flux d.coeff.b d.act d.geo hp

theorem column_ne (y : ℝ) : column d y ≠ 0 := by
  intro hn
  have h0 : ∀ p ∈ band g c, (0:Speed) (PhaseUpper.toSpeed p) =
      PhaseLaw.flux (U d) (V₀ d) p - PhaseScalar.level p := by
    intro p hp
    rw [leading_flux d hp,sub_self]
    rfl
  have he := PhaseBracket.descent (PhaseOrbit.stable g c) (u_reg d).family (v_reg d).family
    (fun _ _ => contDiffAt_const) h0 (inside d y)
  have hb : area (U d) (V₀ d) (center y) = 0 := by
    change step ex (U d) (center y) = 0 at hn
    simp [area,PhaseLine.total,bracket,hn,sine]
  have hs (t : ℝ) : sweepL t (center y) = center y := PhaseOrbit.origin 1 y t
  simp [PhaseAverage.rotationAverage,PhaseAverage.avg,hs,hb,PhaseAverage.dir] at he

lemma column_bound (y : ℝ) : ∃ B, ∀ s, |column d y s| ≤ B := by
  obtain ⟨B,hB,h⟩ := ((u_reg d).next ex).family.param.fast _ (inside d y) 1 one_pos
  exact ⟨B,fun s => (h.self_of_nhds s).trans (mul_le_of_le_one_right hB.le
    (Real.exp_le_one_iff.mpr (by simp)))⟩

lemma column_smooth (y : ℝ) : ContDiff ℝ ∞ (column d y) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (PhaseJoint.smoothAt ((u_reg d).next ex).family (inside d y) s).comp s
    (f:=fun r => (center y,r)) (by fun_prop)

end Tangential.PhaseProjection
