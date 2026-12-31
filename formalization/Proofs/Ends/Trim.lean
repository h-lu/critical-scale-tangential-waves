module
public import Proofs.Ends.Reverse

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l : ℝ} {v : Jet} {a : Line} {f φ : Field}

structure Trim (l : ℝ) (a : Line) : Prop where
  pos : 0 < l
  reg : ContDiff ℝ ∞ a
  off : ∀ t, 3*l/4 < t → a t = 0

lemma Trim.diff (ha : Trim l a) : Trim l (deriv a) := by
  refine ⟨ha.pos,(contDiff_infty_iff_deriv.mp ha.reg).2,fun t ht => ?_⟩
  have h : a =ᶠ[𝓝 t] 0 := by
    filter_upwards [lt_mem_nhds ht] with z hz using ha.off z hz
  rw [h.deriv_eq]; simp

lemma Trim.test (ha : Trim l a) (h : testOn H φ) : testOn (slab l) (mult φ a) := by
  refine ⟨mult_reg h.1 ha.reg,mult_compact h.2.1 _,?_⟩
  have hs : tsupport (mult φ a) ⊆ {p : Pt | p.2 ≤ 3*l/4} := by
    refine closure_minimal ?_ (isClosed_le continuous_snd continuous_const)
    intro x hx
    change x.2 ≤ _
    exact le_of_not_gt (fun ht => hx (by rw [mult_val,ha.off _ ht,mul_zero]))
  have ht : tsupport (mult φ a) ⊆ tsupport φ := tsupport_mul_subset_left
  exact fun x hx => ⟨h.2.2 (ht hx),lt_of_le_of_lt (hs hx) (by linarith [ha.pos])⟩

lemma Trim.offH (ha : Trim l a) {p : Pt} (hp : 0 < p.2) (hu : p ∉ slab l) :
    a p.2 = 0 :=
  ha.off _ (by have := le_of_not_gt (fun h => hu ⟨hp,h⟩); linarith [ha.pos])

lemma on_slab (l : ℝ) : (volume.restrict H).restrict (slab l) = volume.restrict (slab l) :=
  Measure.restrict_restrict_of_subset (show slab l ⊆ H from fun _ h => h.1)

lemma indicator_eq (hh : ∀ p : Pt, 0 < p.2 → p ∉ slab l → f p = 0) :
    (slab l).indicator f =ᵐ[volume.restrict H] f := by
  filter_upwards [H_mem] with p hp
  by_cases hu : p ∈ slab l
  · exact indicator_of_mem hu _
  rw [indicator_of_notMem hu,hh _ hp hu]

lemma int_trim (hh : ∀ p : Pt, 0 < p.2 → p ∉ slab l → f p = 0) :
    (∫ p in H, f p) = ∫ p in slab l, f p := by
  rw [← integral_congr_ae (indicator_eq hh),integral_indicator (slab_o l).measurableSet,on_slab]

lemma Trim.bdd (ha : Trim l a) : ∃ B : ℝ, ∀ᵐ p ∂volume.restrict (slab l), ‖a p.2‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=l)).exists_bound_of_continuousOn
    ha.reg.continuous.continuousOn
  exact ⟨B,(slab_mem l).mono fun p hp => hB _ (Ioo_subset_Icc_self hp)⟩

lemma Trim.sq (ha : Trim l a) (hf : MemLp f 2 (volume.restrict (slab l))) :
    MemLp (mult f a) 2 (volume.restrict H) := by
  obtain ⟨B,hB⟩ := ha.bdd
  refine MemLp.ae_eq (indicator_eq (l:=l) (fun p hp hu => by
    rw [mult_val,ha.offH hp hu,mul_zero])) ?_
  rw [memLp_indicator_iff_restrict (slab_o l).measurableSet.nullMeasurableSet,on_slab]
  simp only [show mult f a = _ from funext (mult_val f a)]
  refine (hf.mul_const B).mono (hf.aestronglyMeasurable.mul
    (ha.reg.continuous.comp continuous_snd).aestronglyMeasurable) ?_
  filter_upwards [hB] with p hp
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hp.trans (le_abs_self B)) (norm_nonneg _)

lemma Trim.weight (ha : Trim l a) (hf : IntegrableOn (fun p => |p.1| *f p ^ 2) (slab l)) :
    IntegrableOn (fun p => |p.1| *mult f a p ^ 2) H := by
  obtain ⟨B,hB⟩ := ha.bdd
  refine Integrable.congr ?_ (indicator_eq (l:=l) (fun p hp hu => by
    simp [mult_val,ha.offH hp hu]))
  rw [integrable_indicator_iff (slab_o l).measurableSet,IntegrableOn,on_slab]
  simp only [mult_val,mul_pow,← mul_assoc]
  refine hf.mul_bdd (c:=B^2) ((ha.reg.continuous.comp continuous_snd).pow 2).aestronglyMeasurable ?_
  filter_upwards [hB] with p hp
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hp _

end Tangential.Ends
