module
public import Proofs.Direction.Slope

/-! Comparison of an even cell with its projection on the first positive line mode. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


abbrev P (c : Cells) (W : Field) := Tail.proj c.φplus W
abbrev D (c : Cells) (W : Field) := Tail.proj c.φplus (dy W)
abbrev G (c : Cells) (W : Field) := Tail.proj c.φplus (dy (dy W))

variable {c : Cells} {W f : Field}

lemma section_bdd (h : NormalDecay f) : ∃ C, ∀ z, |sectionInt f z| ≤ C := by
  obtain ⟨C,_,b⟩ := h.2 1 one_pos
  refine ⟨∫ s : ℝ, C * exp (-1 * |s|),fun z => abs_integral_le_integral_abs.trans ?_⟩
  exact integral_mono (h.slice z).abs ((exp_abs_int one_pos).const_mul C) (fun s => b () (s,z))

lemma proj_bdd (hc : c.Lines) (h : PositiveCell c.upper W) (r : ℝ) :
    ∃ C : ℝ, ∀ z, |D c W z + r * P c W z| ≤ C := by
  have hφ := hc.upper_mode.1.decay hc.isUpper.confines
  have hf : SmoothRapid W := h.higher hc.isUpper
  obtain ⟨A,a⟩ := section_bdd (hf.decay.prod hφ)
  obtain ⟨B,b⟩ := section_bdd (hf.y.decay.prod hφ)
  exact ⟨B + |r| * A,fun z => (abs_add_le ..).trans (add_le_add (b z) (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a z) (abs_nonneg _)))⟩

lemma proj_derivs (hc : c.Lines) (h : PositiveCell c.upper W) :
    (∀ t, HasDerivAt (P c W) (D c W t) t) ∧ (∀ t, HasDerivAt (D c W) (G c W t) t) := by
  have hφ := hc.upper_mode.1.decay hc.isUpper.confines
  have hf : SmoothRapid W := h.higher hc.isUpper
  exact ⟨Tail.proj_deriv (hf.smooth.differentiable (by simp)) hf.decay hf.y.decay hφ,
    Tail.proj_deriv (hf.y.smooth.differentiable (by simp)) hf.y.decay hf.y.y.decay hφ⟩

lemma proj_even (c : Cells) (he : EvenZ W) (z : ℝ) : P c W (-z) = P c W z := by
  simp only [P,Tail.proj,he _ _]

lemma proj_odd (c : Cells) (he : EvenZ W) (hd : Differentiable ℝ W) (z : ℝ) :
    D c W (-z) = -D c W z := by
  simp only [D,Tail.proj,he.odd hd,neg_mul,integral_neg]

lemma projection_growth (hc : c.Lines) (h : PositiveCell c.upper W) (he : EvenZ W)
    (x z : ℝ) : P c W (z+x) ≤ exp (c.μ*|z|) * P c W x := by
  obtain ⟨hp,hq⟩ := proj_derivs hc h
  obtain ⟨_,hb⟩ := proj_bdd hc h c.μ
  have hs (t : ℝ) : D c W t ≤ c.μ * P c W t := by
    have hu (y : ℝ) (_ : -t ≤ y) : G c W y ≤ c.μ^2 * P c W y :=
      (Tail.equation hc hc.upper_mode.1 h y).trans_le
        (sub_le_self _ (Tail.source_pos hc h y).le)
    have hh := slope_lower hc.mu_pos hp hq hb hu
    rw [proj_even c he,proj_odd c he (h.1.1.differentiable (by decide))] at hh
    linarith only [hh]
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    simpa using log_growth hp hs (show x ≤ z + x from le_add_of_nonneg_left hz)
  rw [abs_of_nonpos hz,← proj_even c he (z+x),← proj_even c he x]
  have hh := log_growth hp hs (show -x ≤ -(z+x) by linarith)
  rwa [show -(z+x) - -x = -z by ring] at hh

end Tangential.Deformation

