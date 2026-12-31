module
public import Proofs.TrialWeak.Density

/-! Extending the certified finite-dimensional inequality to the entire weak square form. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Finset
open scoped RealInnerProductSpace
variable {f V : Field}

lemma mul_l2 (hv : Continuous V) (hf : Wall.L sqr f) : Wall.L sqr (V*f) := by
  obtain ⟨B,hB⟩ := Rect.compact.exists_bound_of_continuousOn hv.continuousOn
  refine hf.of_le_mul (c:=B) (hv.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Rect.meas] with p hp
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _)

lemma proj_l2 (s : Finset Idx) (f : Field) : Wall.L sqr (proj s id f) :=
  square_l2 (proj_smooth ..).continuous

lemma weight_limit (hv : Continuous V) (hf : Wall.L sqr f) :
    Tendsto (fun s : Finset Idx => M (V*proj s id f) (proj s id f))
      atTop (𝓝 (M (V*f) f)) := by
  have hl : Tendsto (fun s : Finset Idx => (proj_l2 s f).toLp _) atTop (𝓝 (hf.toLp _)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact (projection_limit hf).congr (fun s => by rw [size_sub hf (proj_l2 s f),norm_sub_rev])
  obtain ⟨B,hB⟩ := Rect.compact.exists_bound_of_continuousOn hv.continuousOn
  have ht : Tendsto (fun s : Finset Idx => (mul_l2 hv (proj_l2 s f)).toLp _)
      atTop (𝓝 ((mul_l2 hv hf).toLp _)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hl).const_mul B
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun s => norm_nonneg _) (fun s => ?_)
    rw [← MemLp.toLp_sub,← MemLp.toLp_sub]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ae_restrict_mem Rect.meas,((mul_l2 hv (proj_l2 s f)).sub (mul_l2 hv hf)).coeFn_toLp,
      ((proj_l2 s f).sub hf).coeFn_toLp] with p hp h₁ h₂
    rw [h₁,h₂,← mul_sub,Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _)
  have hh := ht.inner (𝕜:=ℝ) hl
  rw [Wall.inner_eq (mul_l2 hv hf).coeFn_toLp hf.coeFn_toLp] at hh
  exact hh.congr (fun s => Wall.inner_eq (mul_l2 hv (proj_l2 s f)).coeFn_toLp
    (proj_l2 s f).coeFn_toLp)

lemma mass_limit (hf : Wall.L sqr f) :
    Tendsto (fun s : Finset Idx => M (proj s id f) (proj s id f)) atTop (𝓝 (M f f)) := by
  simpa only [one_mul] using weight_limit (V:=1) continuous_const hf

theorem Form.transfer {s : Finset ℕ} {r : ℕ → Idx} {k z w d : ℝ} {U : Field}
    {a : Vec} {v : Jet} (h : Form v) (hs : Check s r k z U a)
    (hz : constraint s r a v.1 = 0) (hv : Continuous V) (hk : k^2 ≤ w^2)
    (hm : ∀ x ∈ sqr, U x-z ≤ V x-d) :
    d*M v.1 v.1 ≤ energy w v + M (V*v.1) v.1 := by
  have ha := weight_limit hv h.square.1
  have hb := (mass_limit h.square.1).const_mul d
  apply sub_nonneg.mp
  apply ge_of_tendsto ((ha.const_add (energy w v)).sub hb)
  filter_upwards [eventually_ge_atTop (s.image r)] with t ht
  have he : constraint s r a (proj t id v.1) = 0 := by
    rw [← hz,constraint,constraint,lin,lin]
    refine sum_congr rfl fun i hi => ?_
    have hr : InjOn (id : Idx → Idx) t := injOn_id _
    have hp := M_proj hr v.1 (ht (mem_image_of_mem r hi))
    simp only [coef,id_eq] at hp ⊢
    rw [hp]
  exact (hs.compare (proj_smooth ..) he hv hk hm).trans
    (sub_le_sub (add_le_add (h.contract t w) le_rfl) le_rfl)

end Tangential.TrialWeak
