module
public import Proofs.PhaseAverage.Linear

/-! Expanding spatial derivatives of the average in a fixed finite basis. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {u : E → ℝ} {F : ℝ → E → ℝ} {p v : E} {w : Line}
  {T t : ℝ} {n m : ℕ} {Q : ℝ → E →L[ℝ] E}

def dir (v : E) (u : E → ℝ) := fun x => fderiv ℝ u x v

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ E)

def factor (w : Line) (Q : ℝ → E →L[ℝ] E) (v : E) (i : ι) : Line :=
  fun r => w r * b.repr (Q r v) i

variable (h : Motion U T Q) (hw : Continuous w) (hu : ContDiffOn ℝ ∞ u U)
include h hw

omit [Fintype ι] in
lemma continuous_factor (v : E) (i : ι) : Continuous (factor b w Q v i) :=
  hw.mul ((LinearMap.toContinuousLinearMap (b.coord i)).continuous.comp
    (h.continuous.clm_apply continuous_const))

include hu

omit hw [FiniteDimensional ℝ E] in
lemma smooth_dir (v : E) : ContDiffOn ℝ ∞ (dir v u) U :=
  (hu.fderiv_of_isOpen h.opened (m:=∞) (by simp)).clm_apply contDiffOn_const

lemma split (hp : p ∈ U) (v : E) :
    fderiv ℝ (avg T Q w u) p v = ∑ i, avg T Q (factor b w Q v i) (dir (b i) u) p := by
  rw [direction h hw hu hp]
  unfold avg
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    conv_lhs => rw [← b.sum_repr (Q r v),map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,← mul_assoc]
    rfl
  intro i _
  have hc : ContinuousOn (fun r => factor b w Q v i r * dir (b i) u (Q r p)) (Icc 0 T) :=
    (continuous_factor b h hw v i).continuousOn.mul ((smooth_dir h hu _).continuousOn.comp
      (h.continuous.clm_apply continuous_const).continuousOn (fun r hr => h.maps _ hr hp))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma smooth_avg : ContDiffOn ℝ ∞ (avg T Q w u) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing w u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (derivative h hw hu hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen h.opened,contDiffOn_clm_apply]
    refine ⟨fun x hx => (derivative h hw hu hx).differentiableAt.differentiableWithinAt,
      by simp,fun v => ?_⟩
    let b := Module.finBasis ℝ E
    refine (ContDiffOn.sum (s:=Finset.univ) (fun i _ =>
      ih (continuous_factor b h hw v i) (smooth_dir h hu (b i)))).congr ?_
    exact fun _ hp => split b h hw hu hp v

end Tangential.PhaseAverage
