module
public import Proofs.HalfGap.Algebra

/-! Section orthogonality annihilates the divided difference. Smooth cutoffs produce no boundary term. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Ends Deformation

def Orth (S : Set Pt) (f u : Field) :=
  ∀ᵐ z : ℝ, (0,z) ∈ S → (∫ s, f (s,z) * u (s,z)) = 0

variable {f u : Field} {l t K : ℝ} {d : ℝ → Line}

lemma Orth.on_slab (h : Orth (slab l) f u) (hi : IntegrableOn (f*u) (slab l)) :
    (∫ p in slab l, f p * u p) = 0 := by
  rw [IntegrableOn,slab_layer,layer_meas] at hi
  change (∫ p in Tangential.slab l, (f*u) p) = 0
  rw [slab_layer,layer_meas,integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioo] with z hz hm using hz hm

lemma Orth.half (h : Orth Ends.H f u) (hi : IntegrableOn (f*u) Ends.H) :
    (∫ p in Ends.H, f p * u p) = 0 := by
  have he : volume.restrict Ends.H = (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))) := by
    change (Measure.prod volume volume).restrict _ = _
    rw [show Ends.H = univ ×ˢ Ioi (0:ℝ) by ext; simp [Ends.H,halfRegion],
      ← Measure.prod_restrict,Measure.restrict_univ]
  rw [IntegrableOn,he] at hi
  change (∫ p in Ends.H, (f*u) p) = 0
  rw [he,integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioi] with z hz hm using hz hm

lemma divided_deriv (hf : SmoothRapid f) (t : ℝ) (p : Pt) :
    dy f p = divided f t p + (p.2-t)*dy (divided f t) p := by
  have he : (fun z => (z-t)*divided f t (p.1,z)) = fun z => f (p.1,z) - f (p.1,t) :=
    funext (mul_divided t hf p.1)
  have h1 := ((hasDerivAt_id' p.2).sub_const t).fun_mul
    (slice_y ((hf.divided t).smooth.differentiable (by simp)) p)
  rw [he,one_mul] at h1
  exact ((slice_y (hf.smooth.differentiable (by simp)) p).sub_const _).unique h1

lemma Orth.divided (h : Orth (slab l) f u) (hf : SmoothRapid f) (ht : ∀ s, f (s,t) = 0)
    (q : Line) : Orth (slab l) (Ends.mult (Deformation.divided f t) q) u := by
  filter_upwards [h,show ∀ᵐ z : ℝ, z ≠ t from ae_iff.mpr (by simp)] with z hz hne hm
  have he (s) : Ends.mult (Deformation.divided f t) q (s,z) * u (s,z) =
      (q z/(z-t)) * (f (s,z) * u (s,z)) := by
    have hh := mul_divided t hf s z
    rw [ht,sub_zero] at hh
    rw [mult_val,← hh]
    dsimp only
    have := sub_ne_zero.mpr hne
    field_simp
  simp only [he,integral_const_mul,hz hm,mul_zero]

lemma thin_zero (h : Thin t K d) (hi : IntegrableOn u (slab l)) :
    Tendsto (fun e => ∫ p in slab l, u p * ((p.2-t)*d e p.2)) (𝓝[>] 0) (𝓝 0) := by
  suffices Tendsto (fun e => ∫ p in slab l, u p * ((p.2-t)*d e p.2)) (𝓝[>] 0)
      (𝓝 (∫ _ in slab l, (0:ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun e => hi.aestronglyMeasurable.mul
      (((continuous_snd.sub continuous_const).mul ((h.cont e).comp continuous_snd))).aestronglyMeasurable)
    ?_ (hi.abs.mul_const K) ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases le_total e |p.2-t| with hl|hl
    · rw [h.off e he _ hl,mul_zero,abs_zero]; exact h.pos.le
    rw [abs_mul]
    exact (mul_le_mul hl (h.bdd _ he _) (abs_nonneg _) he.le).trans_eq (mul_div_cancel₀ _ he.ne')
  filter_upwards [ae_restrict_of_ae (ae_snd_ne t)] with p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hp)))] with e he hlt
  rw [h.off _ he _ hlt.le,mul_zero,mul_zero]

end Tangential.HalfGap

