module
public import Proofs.Expansion.Series

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {δ e : ℝ} {g : Geometry} {F : Family} {f : Sheet} {n : ℕ}

def trace (g : Geometry) (F : Family) : Data := fun h p => F h p.1 (p.2 • g.normal p.1)

def line (g : Geometry) (f : Sheet) : Field := fun p => f p.1 (p.2 • g.normal p.1)

lemma normal_bound (hg : g.Admissible) (y : ℝ) (z : Pt) :
    ‖z.1 • g.normal y‖ ≤ ‖z‖ := by
  have he := norm_le_mag (z.1 • g.normal y)
  rw [Arc.mag_scale,hg.frame.n_unit,mul_one,← Real.norm_eq_abs] at he
  exact he.trans (norm_fst_le _)

lemma normal_weight (hg : g.Admissible) (y : ℝ) (z : Pt) (n : ℕ) :
    Jet.W (z.1 • g.normal y) ^ n ≤ Jet.W z ^ n :=
  pow_le_pow_left₀ (Jet.pos _).le (add_le_add le_rfl (normal_bound hg y z)) _

lemma nice_line (hg : g.Admissible) (hf : Nice f) : Nice (plain (line g f)) := by
  obtain ⟨hs,C,hC,k,hb⟩ := hf
  exact ⟨fun y => (hs y).comp (contDiff_fst.smul (contDiff_const (c:=g.normal y))),C,hC,k,
    fun y z => (hb y _).trans (mul_le_mul_of_nonneg_left (normal_weight hg y z k) hC.le)⟩

lemma pack_series (hg : g.Admissible) (h : Expands δ n F) :
    Expands δ n (pack (trace g F)) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,k,hb⟩ := h.moderate
    refine ⟨C,hC,k,?_⟩
    filter_upwards [hb,small_one] with t ht hp y z hz
    exact (ht y _ ((mul_le_mul_of_nonneg_left (normal_bound hg y z) hp.1.le).trans hz)).trans
      (mul_le_mul_of_nonneg_left (normal_weight hg y z k) hC.le)
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := h
    exact ⟨_,nice_line hg hf,ih h⟩

lemma trace_series (hg : g.Admissible) (he : 0 < e) (hd : e < δ) (h : Full δ F) :
    Series e (trace g F) := fun n => pack_series hg (h.series e he hd n)

end Tangential.Wall.Expansion
