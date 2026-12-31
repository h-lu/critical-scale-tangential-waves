module
public import Proofs.Graph.Angles
public import Proofs.Weak.Cutoff
public import Proofs.Branch.Angles

/-! Periodic representatives of graph limits and weak differentiation on the cover. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {T : ℝ} {f g : Field} {F : ℕ → Field}

structure Lift (T : ℝ) (F : ℕ → Field) (f : Field) : Prop extends InMass (some T) F f where
  smooth : ∀ n, Core T (F n)
  per : Period f T
  meas : StronglyMeasurable f

lemma lift_limit {u : ℕ → D T} {x : H T}
    (h : Tendsto (fun n => D.embed (u n)) atTop (𝓝 x)) :
    ∃ f, Lift T (fun n => (u n).val) f := by
  obtain ⟨φ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let f := fun p => limUnder atTop (fun n => (u (φ n)).val p)
  have ha : (x : Field) =ᵐ[volume.restrict (region (some T))] f := by
    filter_upwards [he,ae_all_iff.mpr (fun n => D.ae (u n))] with p hp hu
    exact ((hp.congr' (Eventually.of_forall fun n => hu (φ n))).limUnder_eq).symm
  have hl := (Lp.memLp x).ae_eq ha
  refine ⟨f,⟨fun n => (u n).good.l2,hl,?_⟩,fun n => (u n).good,?_,?_⟩
  · rw [show hl.toLp f = x from Lp.ext (hl.coeFn_toLp.trans ha.symm)]
    exact h
  · exact funext fun p => congrArg (limUnder atTop) (funext fun n =>
      congrFun (u (φ n)).good.period p)
  · exact StronglyMeasurable.limUnder (f := fun n => (u (φ n)).val)
      (fun n => (u (φ n)).good.smooth.continuous.stronglyMeasurable)

namespace Lift
variable (h : Lift T F f)
include h

lemma local_int (ht : 0 < T) : LocallyIntegrableOn f univ := by
  apply locallyIntegrableOn_univ.mpr
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hh : Period (fun x => f x ^ 2) T := by simp only [sq]; exact h.per.mul h.per
  have hk := (hh.locallyIntegrable ht h.last.integrable_sq).integrableOn_isCompact hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  exact ((memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr hk).integrable (by norm_num)

lemma test (ht : 0 < T) (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, F n x * g x) atTop (𝓝 (∫ x, f x * g x)) := by
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt (R/T)
  rw [div_lt_iff₀ ht] at hk
  let S := belt (-(k*T)) (k*T)
  have hg2 : MemLp g 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrable_of_hasCompactSupport (by simp only [sq]; exact hs.mul_left)).integrableOn
  have eq (u : Field) : (∫ x, u x * g x) = ∫ x in S, u x * g x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : g x = 0 := by
      by_contra! hn
      have hh := hR x (subset_tsupport g hn)
      rw [Real.norm_eq_abs] at hh
      have hl := abs_lt.mp (hh.trans_lt hk)
      exact hx ⟨hl.1,hl.2.le⟩
    rw [hz,mul_zero]
  have bound {u : Field} (hu : Period u T) (hi : L2Cell (some T) u) (hm : StronglyMeasurable u) :
      MemLp u 2 (volume.restrict S) ∧
      (∫ x in S, u x ^ 2) = 2*k * massNorm (some T) u ^ 2 := by
    have hh : Period (fun x => u x^2) T := by simp only [sq]; exact hu.mul hu
    obtain ⟨h₁,h₂⟩ := hh.belt_both ht hi.integrable_sq k
    rw [massNorm_sq,pair_self]
    exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h₁,h₂⟩
  have he (n : ℕ) : |(∫ x, F n x * g x) - ∫ x, f x * g x| ≤
      Real.sqrt (2*k) * massNorm (some T) (F n-f) * l2Norm S g := by
    have hm := (h.smooth n).smooth.continuous.stronglyMeasurable
    have ha : Allowed (some T) (F n-f) := Allowed.sub ⟨ht,(h.smooth n).period⟩ ⟨ht,h.per⟩
    obtain ⟨hi,hj⟩ := bound ha.2 ((h.l2 n).sub h.last) (hm.sub h.meas)
    have h1 := integral_cs hi hg2
    rw [hj,Real.sqrt_mul (by positivity),Real.sqrt_sq (massNorm_nonneg _ _)] at h1
    erw [eq (F n),eq f,← integral_sub' ((bound (h.smooth n).period (h.l2 n) hm).1.integrable_mul hg2)
      ((bound h.per h.last h.meas).1.integrable_mul hg2)]
    simp only [Pi.sub_apply,sub_mul,Pi.mul_apply] at h1 ⊢
    exact h1
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _) he
  simpa only [mul_zero,zero_mul] using (h.diff.const_mul (Real.sqrt (2*k))).mul_const (l2Norm S g)

end Lift
end Tangential.StressGraph
