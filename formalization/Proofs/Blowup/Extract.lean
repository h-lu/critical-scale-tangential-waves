module
public import Proofs.Blowup.Local

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Real
variable {F : ℕ → Field}

lemma atan_dist (x y : ℝ) :
    dist (arctan x / π) (arctan y / π) ≤ dist x y := by
  have h := line_dist_le (B:=1) hasDerivAt_arctan (fun s => by
    rw [abs_of_pos (by positivity : (0:ℝ) < 1/(1+s^2))]
    exact div_le_self one_pos.le (le_add_of_nonneg_right (sq_nonneg _))) x y
  rw [one_mul] at h
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos pi_pos,Real.dist_eq]
  exact (div_le_self (abs_nonneg _) (by linarith only [pi_gt_three])).trans h

theorem extract (hs : ∀ n, ContDiff ℝ 2 (F n))
    (hb : Limited F) (hl : Limited (fun n => lap (F n))) :
    ∃ (σ : ℕ → ℕ) (f : Field), StrictMono σ ∧ Continuous f ∧ Follows (F ∘ σ) f := by
  let G : ℕ → Field := fun n x => arctan (F n x) / π
  have hn (x) : ∀ᶠ n in atTop, |G n x| ≤ 1 := by
    filter_upwards with n
    unfold G
    rw [abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos,one_mul,abs_le]
    constructor <;> linarith [arctan_lt_pi_div_two (F n x),neg_pi_div_two_lt_arctan (F n x),pi_pos]
  obtain ⟨σ,g,hσ,hg,ht⟩ := growing_extract hn (fun x => by
    obtain ⟨L,hL,h⟩ := hb.lip hs hl x
    refine ⟨L,hL,?_⟩
    filter_upwards [h] with n h y hy
    exact (atan_dist ..).trans (h y hy))
  have he (x) (a : ℕ → Pt) (ha : Tendsto a atTop (𝓝 x)) :
      Tendsto (fun n => arctan (F (σ n) (a n))) atTop (𝓝 (g x * π)) := by
    simpa only [G,div_mul_cancel₀ _ pi_pos.ne'] using (ht x a ha).mul_const π
  have hc (x) : ContinuousAt Real.tan (g x*π) := by
    obtain ⟨B,_,hh⟩ := hb {x} isCompact_singleton
    have hy := (hσ.tendsto_atTop.eventually hh).mono fun n h => abs_le.mp (h _ (mem_singleton x))
    have hu := he x _ tendsto_const_nhds
    apply Real.continuousAt_tan.mpr
    refine (Real.cos_pos_of_mem_Ioo ⟨(neg_pi_div_two_lt_arctan (-B)).trans_le ?_,
      lt_of_le_of_lt ?_ (arctan_lt_pi_div_two B)⟩).ne'
    · exact ge_of_tendsto hu (hy.mono fun _ h => arctan_le_arctan_iff.mpr h.1)
    exact le_of_tendsto hu (hy.mono fun _ h => arctan_le_arctan_iff.mpr h.2)
  refine ⟨σ,fun x => Real.tan (g x*π),hσ,continuous_iff_continuousAt.mpr (fun x =>
    (hc x).comp (f:=fun z => g z*π) (hg.mul continuous_const).continuousAt),fun x a ha => ?_⟩
  simpa only [Function.comp_def,Real.tan_arctan] using (hc x).tendsto.comp (he x a ha)

end Tangential.Wall.Blowup
