module
public import Proofs.PhaseAverage.Directions

/-! Preservation of small-parameter orders by compact integration over a linear motion. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {u : E → ℝ} {F : ℝ → E → ℝ} {p v : E} {w : Line}
  {T t : ℝ} {n m : ℕ} {Q : ℝ → E →L[ℝ] E}

variable {D : Domain E}

lemma finite_add {ι : Type*} {G : ι → ℝ → E → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Tier D (Rate D n 0) m (G i)) :
    Tier D (Rate D n 0) m (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Tier.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma size (hw : Continuous w) (hq : ∀ t r, r ∈ Icc 0 T → MapsTo (Q r) (D.set t) (D.set t))
    (hf : Rate D n 0 F) : Rate D n 0 (fun t => avg T Q w (F t)) := by
  obtain ⟨C,hC,hb⟩ := hf
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    hw.continuousOn
  let L := volume.real (Ioo 0 T)
  have hn : 0 ≤ L := measureReal_nonneg
  refine ⟨(|B|+1)*C*(L+1),by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hp x hx
  have hh : 0 < t := hp
  rw [avg,← Real.norm_eq_abs]
  have he : ∀ r ∈ Ioo 0 T, ‖w r * F t (Q r x)‖ ≤ (|B|+1)*(C*t^n) := by
    intro r hr
    have hv := ht _ (hq t r (Ioo_subset_Icc_self hr) hx)
    simp only [weight,zero_mul,exp_zero,one_mul] at hv
    rw [norm_mul,Real.norm_eq_abs (F t _)]
    exact mul_le_mul ((hB _ (Ioo_subset_Icc_self hr)).trans
      ((le_abs_self _).trans (lt_add_one _).le)) hv (abs_nonneg _) (by positivity)
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top he).trans ?_
  rw [weight,zero_mul,exp_zero,one_mul,← mul_assoc,mul_right_comm _ (t^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lt_add_one L).le
    (by positivity)) (by positivity)

lemma bounded [FiniteDimensional ℝ E] (h : Motion U T Q)
    (hs : ∀ t, D.set t ⊆ U) (hq : ∀ t r, r ∈ Icc 0 T → MapsTo (Q r) (D.set t) (D.set t))
    (hw : Continuous w) (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiffOn ℝ ∞ (F t) U)
    (hf : Bounded D n F) : Bounded D n (fun t => avg T Q w (F t)) := by
  intro m
  induction m generalizing F w with
  | zero =>
    refine ⟨?_,size hw hq hf.base⟩
    filter_upwards [hu] with t ht x hx
    exact (smooth_avg h hw ht).contDiffAt (h.opened.mem_nhds (hs _ hx))
  | succ m ih =>
    refine ⟨ih hw hu hf,fun v => ?_⟩
    let b := Module.finBasis ℝ E
    have hh (i) := ih (continuous_factor b h hw v i)
      (hu.mono (fun _ ht => smooth_dir h ht (b i))) (hf.next (b i))
    refine (finite_add (s:=Finset.univ) (fun i _ => hh i)).congr ?_
    filter_upwards [hu] with t ht x hx
    filter_upwards [h.opened.mem_nhds (hs _ hx)] with y hy
    simp only [Finset.sum_apply,PhaseBound.diff]
    exact (split b h hw ht hy v).symm

end Tangential.PhaseAverage
