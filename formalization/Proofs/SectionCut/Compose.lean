module
public import Proofs.SectionBlend.Raw

/-! Control of smooth scalar compositions on a common compact range. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {ι : Type*} {F : ι → Field} {f : Line} {K : Set ℝ}

lemma compose (h : Control 0 F) (hk : IsCompact K) (hv : ∀ i p, F i p ∈ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) : Control 0 (fun i => f ∘ F i) := by
  intro k
  induction k generalizing f with
  | zero =>
    have hc : ContinuousOn f K := fun x hx => (hf _ hx).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
    refine ⟨fun i => contDiff_iff_contDiffAt.mpr fun p =>
      (hf _ (hv i p)).comp p (h.smooth i).contDiffAt,|B|+1,by positivity,fun i p => ?_⟩
    rw [zero_mul,exp_zero,mul_one,← Real.norm_eq_abs]
    exact (hB _ (hv i p)).trans ((le_abs_self B).trans (lt_add_one _).le)
  | succ k ih =>
    have hd := ih (f:=deriv f) (fun x hx => (hf x hx).derivWithin (by simp))
    have ht (i p) := ((hf _ (hv i p)).differentiableAt (by simp)).hasDerivAt
    have hx : (fun i => dx (f ∘ F i)) = (fun i => deriv f ∘ F i) * (fun i => dx (F i)) :=
      funext fun i => funext fun p => ((ht i p).comp p.1
        (slice_x ((h k).diff i) p)).deriv
    have hy : (fun i => dy (f ∘ F i)) = (fun i => deriv f ∘ F i) * (fun i => dy (F i)) :=
      funext fun i => funext fun p => ((ht i p).comp p.2
        (slice_y ((h k).diff i) p)).deriv
    refine ⟨ih hf,?_,?_⟩
    · rw [hx]
      exact Higher.mul Bound.add (fun ha hb => by simpa only [zero_add] using ha.mul hb)
        hd (h (k+1)).2.1
    rw [hy]
    exact Higher.mul Bound.add (fun ha hb => by simpa only [zero_add] using ha.mul hb)
      hd (h (k+1)).2.2

lemma constants {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) : Control 0 (fun i _ => v i) := by
  refine ordered (fun _ => contDiff_const) (fun i j => ⟨1,one_pos,fun n p => ?_⟩)
  simp only [mixed,iteratedDeriv_const,zero_mul,exp_zero,mul_one]
  split_ifs <;> first | exact hv n | norm_num

lemma periodic_line {T : ℝ} (ht : 0 < T) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f T) : RegularLine f := by
  refine ⟨hf,fun k => ?_⟩
  have he : Function.Periodic (iteratedDeriv k f) T := by
    induction k with
    | zero => simpa using hp
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hk : IsCompact (range (iteratedDeriv k f)) := by
    rw [← he.image_Icc ht 0]
    exact isCompact_Icc.image (hf.continuous_iteratedDeriv k (by simp))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  exact ⟨|B|+1,by positivity,fun z =>
    (show |iteratedDeriv k f z| ≤ B from hB _ (mem_range_self z)).trans
      ((le_abs_self B).trans (lt_add_one _).le)⟩

end Tangential.SectionCut
