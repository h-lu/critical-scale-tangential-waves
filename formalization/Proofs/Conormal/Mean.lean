module
public import Proofs.Conormal.Finite

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {l : ℝ} {u v : Field} {f : Line}

def SmallMean (l : ℝ) (u : Field) :=
  Wall.L (slab l) u ∧
    Tendsto (fun e => sqMass (band (slab l) 0 e) u / e) (𝓝[>] 0) (𝓝 0)

lemma mean (h : Wall.L (slab l) u) (ht : ZTrace (slab l) u 0 f) :
    SmallMean l (u-liftLine f) :=
  ⟨h.sub (by rw [slab_layer]; exact lift_sq ht.1 _ _),ht.2⟩

lemma SmallMean.add (h : SmallMean l u) (k : SmallMean l v) : SmallMean l (u+v) := by
  have ht := (h.2.add k.2).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine ⟨h.1.add k.1,squeeze_zero' ?_ ?_ ht⟩
  · filter_upwards [self_mem_nhdsWithin] with e he using div_nonneg (mass_pos _ _) (le_of_lt he)
  filter_upwards [self_mem_nhdsWithin] with e he
  have hu := h.1.mono_measure (band_restrict 0 e l)
  have hv := k.1.mono_measure (band_restrict 0 e l)
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt he)
  unfold sqMass
  rw [← integral_add hu.integrable_sq hv.integrable_sq,← integral_const_mul]
  apply integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.add hv.integrable_sq).const_mul _)
  intro p
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (u p-v p)]

lemma SmallMean.scale (h : SmallMean l u) (a : ℝ) : SmallMean l (a • u) := by
  have ht := h.2.const_mul (a^2)
  rw [mul_zero] at ht
  refine ⟨h.1.const_smul _,ht.congr (fun e => ?_)⟩
  simp only [sqMass,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,mul_div_assoc]

lemma SmallMean.z (hl : 0 < l) (h : Core (2*l) u) : SmallMean l (zMul u) := by
  obtain ⟨f,hf,hb⟩ := envelope h.decay
  have hi := zL ((strip_of_cell hl (h.form (by positivity))).2.1.1)
  have ht : Tendsto (fun e : ℝ => 2 * e^2 * (∫ s, f s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hh.pow 2).const_mul 2).mul_const (∫ s, f s ^ 2)
  refine ⟨hi,squeeze_zero' ?_ ?_ ht⟩
  · filter_upwards [self_mem_nhdsWithin] with e he using div_nonneg (mass_pos _ _) (le_of_lt he)
  filter_upwards [self_mem_nhdsWithin] with e he
  refine (band_bound (slab_o l).measurableSet he (hf.const_mul e)
    (hi.mono_measure (band_restrict 0 e l)) ?_).trans_eq ?_
  · intro p hp
    have hk := hp.2
    rw [sub_zero] at hk
    rw [zMul,Pi.mul_apply,abs_mul]
    exact mul_le_mul hk.le (hb p) (abs_nonneg _) (le_of_lt he)
  simp only [mul_pow,integral_const_mul,mul_assoc]

lemma SmallMean.unique (hl : 0 < l) (h : SmallMean l u) (hf : MemLp f 2)
    (he : u =ᵐ[volume.restrict (slab l)] liftLine f) : f =ᵐ[volume] 0 := by
  have hz : (∫ s, f s ^ 2) = 0 := by
    apply tendsto_nhds_unique _ h.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with e h₀ h₁
    change 0 < e at h₀
    have hs : band (slab l) 0 e = layer 0 e := by
      ext p
      simp only [band,slab,layer,mem_ofPred,mem_prod,mem_univ,true_and,mem_Ioo,sub_zero,abs_lt]
      constructor <;> intro hh <;> grind
    have hm : sqMass (band (slab l) 0 e) u = sqMass (band (slab l) 0 e) (liftLine f) := by
      apply integral_congr_ae
      filter_upwards [ae_mono (band_restrict 0 e l) he] with p hp
      simp only [hp]
    rw [hm,hs,mass_layer,sub_zero,max_eq_left h₀.le,mul_div_cancel_right₀ _ h₀.ne']
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.integrable_sq).mp hz]
    with s hs
  exact sq_eq_zero_iff.mp hs

end Tangential.Conormal
