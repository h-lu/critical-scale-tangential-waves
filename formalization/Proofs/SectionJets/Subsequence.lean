module
public import Proofs.SectionJets.Basic

/-! Section compactness for arbitrary sequences of phases at a given cell limit. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open GrowthGap SmoothLimit
variable {c : Cells} {W R : ℕ → Field} {f r : Field}

lemma centered_limit (hc : c.Planar) (hw : ∀ n, Base c (W n)) (hr : ∀ n, UnitFrame (W n) (R n))
    (z : ℕ → ℝ) (hf : Pick c f r) (hl : Points (fun n => shift (W n) (z n)) f) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Converges (fun n => shift (R (a n)) (z (a n))) (slice r) := by
  have hW n := (hw n).cell hc
  have hu n := (hW n).shift (z n)
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hf,hr'⟩
  · have hv : Tendsto (fun n => W n (0,z n)) atTop (𝓝 0) := by
      simpa only [shift,zero_add,Pi.zero_apply] using hl (0,0)
    have ht := hv.mul_const (∫ s, c.φplus s)
    rw [zero_mul] at ht
    exact at_zero hc.1 hW (fun n => (hw n).even hc) hr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun n => (Tail.proj_pos hc.1 (hW n) _).le)
        (fun n => TailAxis.peak_proj hc.1 (hW n) _))
  · apply at_line hc hw hr z
    have hh := stress_limit hc.1 hu (.inr (hc.1.deficit.lift hc.1.isUpper.continuous)) hl
    simp_rw [hc.1.stress_shift (hW _)] at hh
    exact hh
  exact ⟨id,strictMono_id,at_varying hc.1 hu
    (fun n => (hr n).shift ((hW n).smooth hc.1.isUpper) _) hf hr' hl⟩

lemma variable_limit (hc : c.Planar) (hw : ∀ n, PositiveCell c.upper (W n))
    (hr : ∀ n, UnitFrame (W n) (R n)) (hf : Pick c f r) (hl : Points W f) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Converges (R ∘ a) (slice r) := by
  choose X A z hX hA he hd using fun n => centered hc (hw n) (hr n)
  have hh : Points (fun n => shift (X n) (z n)) f := by
    simp_rw [← he]; exact hl
  obtain ⟨a,ha,ht⟩ := centered_limit hc hX hA z hf hh
  refine ⟨a,ha,?_⟩
  simpa only [Function.comp_def,hd] using ht

end Tangential.SectionJets
