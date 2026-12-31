module
public import Proofs.Jet.Quadratic

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Blowup
variable {g : Geometry} {p : Field} {h : ℝ}

def ray (p : Field) (x z : Pt) : Line := fun t => p (Blowup.move x t z)

lemma ray_smooth (hp : ContDiff ℝ ∞ p) (x z : Pt) :
    ContDiff ℝ ∞ (ray p x z) := hp.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

lemma ray_iter (hp : ContDiff ℝ ∞ p) (x z : Pt) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (ray p x z) t =
      iteratedFDeriv ℝ n p (Blowup.move x t z) (fun _ => z) := by
  let L : ℝ →L[ℝ] Pt := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hl : ContDiff ℝ ∞ (fun w => p (x+w)) := hp.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv n ((fun w => p (x+w)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hl _ (by simp),
    iteratedFDeriv_comp_add_left,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L,Blowup.move]

def coeff (p : Field) (g : Geometry) (n : ℕ) : Sheet :=
  fun y z => iteratedDeriv n (ray p (g.γ y) z) 0 / n.factorial

lemma ray_bound (hg : g.Admissible) (hp : ContDiff ℝ ∞ p) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z t, Blowup.move x t z ∈ g.closed →
      |iteratedDeriv n (ray p x z) t / n.factorial| ≤ C * W z ^ n := by
  obtain ⟨B,hB⟩ := hg.compact.exists_bound_of_continuousOn
    (hp.continuous_iteratedFDeriv (m:=n) (by simp)).continuousOn
  refine ⟨max 1 B,one_pos.trans_le (le_max_left ..),fun x z t hx => ?_⟩
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [abs_div,Nat.abs_cast]
  apply le_trans (div_le_self (abs_nonneg _) hf)
  rw [ray_iter hp,← Real.norm_eq_abs]
  apply le_trans ((iteratedFDeriv ℝ n p (Blowup.move x t z)).le_opNorm _)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul ((hB _ hx).trans (le_max_right ..))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le z) _) (by positivity)
    (zero_le_one.trans (le_max_left ..))

lemma nice_coeff (hg : g.Admissible) (hp : ContDiff ℝ ∞ p) (n : ℕ) :
    Nice (coeff p g n) := by
  obtain ⟨C,hC,hb⟩ := ray_bound hg hp n
  refine ⟨fun y => ?_,C,hC,n,fun y z => hb _ _ _ ?_⟩
  · unfold coeff
    simp only [ray_iter hp,Blowup.move,zero_smul,add_zero]
    exact ((iteratedFDeriv ℝ n p (g.γ y)).contDiff.comp
      (contDiff_pi.mpr fun _ => contDiff_id)).div_const _
  · simpa [Blowup.move] using (show g.γ y ∈ g.closed from subset_closure (hg.mem y))

end Tangential.Wall.Jet
