module
public import Proofs.SectionJets.Stress

/-! Continuity of section stress and uniform tilted bounds for arbitrary translated cells. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {c : Cells} {F : ℕ → Field} {f : Field}

lemma all_jets (hc : c.Lines) (hF : ∀ n, PositiveCell c.upper (F n)) (m : ℕ) :
    Higher (Tilted 0) m F := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  have hh := deficits hc.isUpper hB hF (fun n x _ =>
    ((hF n).2.1.le_sup x).trans (hb _ (hF n))) (fun n => (hF n).smooth hc.isUpper) m
  exact hh.map fun _ h => by simpa only [Rapid,Bound,Tilted,TangentialBound,zero_mul,add_zero] using h

lemma stress_limit (hc : c.Lines) (hF : ∀ n, PositiveCell c.upper (F n))
    (hf : f = 0 ∨ PositiveCell c.upper f)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => c.stress (F n) 0) atTop (𝓝 (c.stress f 0)) := by
  have hh {w : Field} (hw : w = 0 ∨ PositiveCell c.upper w) :
      c.stress w 0 = (∫ s, w (s,0)*w (s,0)^2)/6 + (∫ s, w (s,0)*dy (dy w) (s,0))/2 -
        (∫ s, dy w (s,0)^2)/2 := by
    rcases hw with rfl|h
    · simp [Cells.stress]
    simpa only [← pow_succ',show 2+1=3 by decide] using! section_value h hc.isUpper 0
  simp_rw [hh hf,fun n => hh (.inr (hF n))]
  obtain ⟨B,_,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨D,_,hd⟩ := hc.isUpper.tangent_bounds 2
  refine Tendsto.sub (Tendsto.add (Tendsto.div_const ?_ _) (Tendsto.div_const ?_ _))
    (Tendsto.div_const ?_ _)
  · apply hc.isUpper.normal_product_limit hF hl (G:=fun n s => F n (s,0)^2) (B:=B^2)
    · exact fun n => (((hF n).1.1.continuous.comp (continuous_id.prodMk continuous_const))).pow _
    · intro n s
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (((hF n).2.1.le_sup _).trans (hb _ (hF n))) _
    exact fun s => (hl (s,0)).pow _
  · apply hc.isUpper.normal_product_limit hF hl (G:=fun n s => dy (dy (F n)) (s,0)) (B:=D)
    · exact fun n => (dy_iter_smooth ((hF n).smooth hc.isUpper) 2).continuous.comp
        (continuous_id.prodMk continuous_const)
    · exact fun n s => hd _ (hF n) (s,0)
    exact fun s => hc.isUpper.fixed_jet_limit hF hl hf 2 (s,0)
  have ht : Trace (fun n => dy (F n)) (fun s => dy f (s,0)) :=
    (near (all_jets hc hF 2).2.2
      (fun s => hc.isUpper.fixed_jet_limit hF hl hf 1 (s,0))).trace
  have hn := ht.norm.pow 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hn
  simpa only [size_sq] using hn

end Tangential.SectionJets
