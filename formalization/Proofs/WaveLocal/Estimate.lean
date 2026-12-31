module
public import Proofs.WaveLocal.Poisson
public import Proofs.Neumann.Regular

/-! Global second-order estimate for the unshifted physical coordinates in the frozen H2size norm. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

theorem estimate (d : Domain S) :
    ∃ K > (0:ℝ), ∀ e : H S, ∀ u : Field, ContDiffOn ℝ ∞ u S →
      ⇑(J S (Wall.inverse S e)) =ᵐ[μ S] u → H2size S u ≤ K*‖e‖ := by
  obtain ⟨C,hC,hb⟩ := (global_control d).mono (subset_closure (s:=S))
  refine ⟨√(1+4*(C+8)),by positivity,fun e u hu he => ?_⟩
  have hr := rep_jet d.opened (hu.of_le (by simp)) he
  obtain ⟨b,_,hi,hj,hd⟩ := hb e u hr hu
  rw [inter_self] at hd
  obtain ⟨hl,hL⟩ := laplace_bound d.opened hu he
  have hm (v : Field) (hv : ∀ p, v p ^ 2 ≤ density u p) :
      sqMass S v ≤ (C+8)*‖e‖^2 := by
    refine (integral_mono_of_nonneg (f:=fun p => v p ^ 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (hi.add (hl.const_mul 2))
      (hd.mono fun p hp => (hv p).trans hp)).trans ?_
    erw [integral_add hi (hl.const_mul 2),integral_const_mul]
    unfold sqMass at hL
    linarith only [hj,hL]
  have ha := hm (dx (dx u)) (fun p => by
    unfold density; linarith only [sq_nonneg (dx (dy u) p),sq_nonneg (dy (dy u) p)])
  have hy := hm (dx (dy u)) (fun p => by
    unfold density
    linarith only [sq_nonneg (dx (dy u) p),sq_nonneg (dy (dy u) p),sq_nonneg (dx (dx u) p)])
  have hz := hm (dy (dy u)) (fun p => by
    unfold density; linarith only [sq_nonneg (dx (dy u) p),sq_nonneg (dx (dx u) p)])
  have hf := pow_le_pow_left₀ (norm_nonneg _) (inverse_bound e) 2
  rw [hr.norm] at hf
  change sqMass S u + (sqMass S (dx u) + sqMass S (dy u)) ≤ _ at hf
  rw [H2size,← Real.sqrt_sq (norm_nonneg e),← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  linarith only [hf,ha,hy,hz]

end Tangential.WaveLocal
