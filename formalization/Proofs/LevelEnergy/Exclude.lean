module
public import Proofs.LevelEnergy.Mass

/-! Uniform nonnegativity on the physical antisymmetric subspace by the whole-plane gap. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

variable (e : Frozen c W R f k q)

include e in
lemma exclude : False := by
  obtain ⟨d,hd,hg⟩ := WholeGap.orthogonal e.planar
  obtain ⟨K,hK⟩ := estimate e
  have hv (n : ℕ) : d * sqMass univ (transverse (cutoff n)*f) ≤
      K * ∫ z, deriv (cutoff n) z ^ 2 := by
    have hp := cutoff_compact n
    have he := hg W R e.matched e.direction _ (cut_form (reg e) (local_form e) hp)
      (GrowthWeight.ortho_cut e.perp _)
    refine he.trans (le_trans ?_ (hK _ hp.der))
    rw [← energy e hp]
    exact le_add_of_nonneg_right (mul_nonneg e.sign (Reflection.mass_sq_nonneg _ _))
  have ht : Tendsto (fun n => d * sqMass univ (transverse (cutoff n)*f)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => K * ∫ z, deriv (cutoff n) z ^ 2) atTop (𝓝 0) from ?_)
      (fun _ => mul_nonneg hd.le (Reflection.mass_sq_nonneg _ _)) hv
    simpa using LiftGap.cutoff_cost_zero.const_mul K
  obtain ⟨m,hm⟩ := survives e
  obtain ⟨C,hC⟩ := compare e m
  have he := ht.const_mul C
  rw [mul_zero] at he
  apply (mul_pos hd hm).not_ge
  apply ge_of_tendsto he
  filter_upwards [hC] with n hn
  exact (mul_le_mul_of_nonneg_left hn hd.le).trans_eq (mul_left_comm ..)

variable {g : Geometry} {A : ℝ → Field} {B : ℝ} {H : Steps} {U R₀ : Solutions}

theorem anti_nonneg (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀) :
    ∀ᶠ n in atTop, LevelSplit.AntiNonneg g (H n) (U n) (R₀ n) := by
  by_contra hn
  obtain ⟨_,_,_,_,_,hf⟩ := LevelMode.reduction hc hg hu hB hs hr hn
  exact exclude hf

end Tangential.LevelEnergy
