module
public import Proofs.Expansion.Chain

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {g : Geometry} {F : Family} {δ e : ℝ} {n : ℕ}

lemma transfer (hg : g.Admissible) (he : 0 < e) (hd : e < δ) (hF : Covariant g F)
    (h : Depth δ n F) : Higher (Laurent e) n (smoothTrace g F) := by
  induction n generalizing F with
  | zero =>
    refine ⟨smoothTrace_reg _ _,((trace_series hg he hd h.base).congr ?_).laurent⟩
    exact (hF.agree hg).mono fun _ ht => ht.symm
  | succ n ih =>
    have hx := ih hF.x h.2.1
    have hy := ih hF.y h.2.2
    have hf := higher_v hg contDiff_fst e n
    have hs := higher_v hg contDiff_snd e n
    have ht := chain hg hF
    exact ⟨ih hF h.1,higher_congr
      (Higher.add Laurent.add (higher_mul hx hf.1) (higher_mul hy hs.1))
      (fun _ => dx_smooth (smoothTrace_reg _ _ _)) (ht.mono fun _ hh => hh.1),
      higher_congr (Higher.add Laurent.add (higher_mul hx hf.2) (higher_mul hy hs.2))
      (fun _ => dy_smooth (smoothTrace_reg _ _ _)) (ht.mono fun _ hh => hh.2)⟩

end Tangential.Wall.Expansion
