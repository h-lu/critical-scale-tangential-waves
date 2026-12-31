module
public import Proofs.Ends.Trace

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l t e K : ℝ} {f : Line} {u g : Field} {d : ℝ → Line}

structure Thin (t K : ℝ) (d : ℝ → Line) : Prop where
  pos : 0 < K
  cont : ∀ e, Continuous (d e)
  bdd : ∀ e, 0 < e → ∀ y, |d e y| ≤ K/e
  off : ∀ e, 0 < e → ∀ y, e ≤ |y-t| → d e y = 0

lemma Thin.int (hd : Thin t K d) (he : 0 < e) (hu : IntegrableOn u (slab l)) :
    IntegrableOn (mult u (d e)) (slab l) := by
  simp only [show mult u (d e) = _ from funext (mult_val _ _)]
  exact hu.mul_bdd (c:=K/e) ((hd.cont _).comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun x => hd.bdd e he _)

lemma band_restrict (t e l : ℝ) : volume.restrict (band (slab l) t e) ≤ volume.restrict (slab l) :=
  Measure.restrict_mono (show band (slab l) t e ⊆ slab l from fun _ h => h.1) le_rfl

lemma Thin.restrict (hd : Thin t K d) (he : 0 < e) (l : ℝ) (u : Field) :
    (∫ p in slab l, mult u (d e) p) = ∫ p in band (slab l) t e, mult u (d e) p := by
  let S := band (slab l) t e
  have hm : MeasurableSet S := (slab_o l).measurableSet.inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const).measurableSet
  have h : mult u (d e) =ᵐ[volume.restrict (slab l)] S.indicator (mult u (d e)) := by
    filter_upwards [slab_mem l] with p hp
    by_cases hx : p ∈ S
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,mult_val,hd.off e he _ (le_of_not_gt fun h => hx ⟨hp,h⟩),mul_zero]
  rw [integral_congr_ae h,integral_indicator hm,Measure.restrict_restrict_of_subset
    (show S ⊆ slab l from fun _ h => h.1)]

lemma Thin.bound (hd : Thin t K d) (he : 0 < e)
    (hu : Wall.L (slab l) u) (hg : Wall.L (slab l) g) :
    |∫ p in slab l, mult (u*g) (d e) p| ≤ K *
      Real.sqrt (sqMass (band (slab l) t e) u / e) *
      Real.sqrt (sqMass (band (slab l) t e) g / e) := by
  let S := band (slab l) t e
  have hu' : Wall.L S (fun p => |u p|) := (hu.mono_measure (band_restrict t e l)).norm
  have hg' : Wall.L S (fun p => |g p|) := (hg.mono_measure (band_restrict t e l)).norm
  have hb := abs_real_inner_le_norm (hu'.toLp _) (hg'.toLp _)
  rw [Wall.inner_eq hu'.coeFn_toLp hg'.coeFn_toLp] at hb
  have hz (v : Field) (h : Wall.L S (fun p => |v p|)) :
      Real.sqrt (sqMass S v / e) = ‖h.toLp _‖ / Real.sqrt e := by
    have hh := Wall.sq_eq h.coeFn_toLp
    simp only [sqMass,sq_abs] at hh
    rw [Real.sqrt_div (mass_pos _ _),sqMass,← hh,Real.sqrt_sq (norm_nonneg _)]
  rw [hd.restrict he,hz u hu',hz g hg']
  have hi := (hd.int he (l:=l) (u:=u*g) (hu.integrable_mul hg)).abs
  calc
    _ ≤ ∫ p in S, |mult (u*g) (d e) p| := abs_integral_le_integral_abs
    _ ≤ ∫ p in S, |u p| * |g p| * (K/e) := by
      refine integral_mono (hi.mono_measure (band_restrict _ _ _))
        ((hu'.integrable_mul hg').mul_const _) ?_
      intro p
      simp only [mult_val,Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_left (hd.bdd e he _) (by positivity)
    _ ≤ ‖hu'.toLp _‖ * ‖hg'.toLp _‖ * (K/e) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (div_nonneg hd.pos.le he.le)
    _ = _ := by have := Real.sqrt_pos.mpr he; field_simp; rw [Real.sq_sqrt he.le]

lemma Thin.error (hd : Thin t K d) (hu : Wall.L (slab l) u) (hg : Wall.L (slab l) g)
    (hf : MemLp f 2) (h : ∀ p : Pt, |g p| ≤ f p.1)
    (hz : Tendsto (fun e => sqMass (band (slab l) t e) u / e) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ p in slab l, mult (u*g) (d e) p) (𝓝[>] 0) (𝓝 0) := by
  have ht := (hz.sqrt.const_mul K).mul_const (Real.sqrt (2 * (∫ s, f s ^ 2)))
  rw [Real.sqrt_zero,mul_zero,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  rw [Real.norm_eq_abs]
  refine (hd.bound he hu hg).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg hd.pos.le (Real.sqrt_nonneg _)))
  exact band_bound (slab_o l).measurableSet he hf (hg.mono_measure (band_restrict t e l))
    (fun p _ => h p)

end Tangential.Ends
