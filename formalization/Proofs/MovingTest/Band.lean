module
public import Proofs.MovingTest.Local

/-! Rapid normal bounds on each bounded tangential interval and compactly cut test fields. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g : Field} {p : Line} {z : ℝ}

lemma Good.local_bound (h : Good f) {b : ℝ} (hb : 0 < b) {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t, t ∈ K → |f (s,t)| ≤ C*exp (-b*|s|) := by
  refine hk.induction_on ⟨1,one_pos,fun _ _ hx => hx.elim⟩
    (fun _ _ hst ⟨C,hC,hh⟩ => ⟨C,hC,fun s t ht => hh s t (hst ht)⟩) ?_ ?_
  · rintro _ _ ⟨C,hC,hh⟩ ⟨D,_,hd⟩
    refine ⟨max C D,hC.trans_le (le_max_left ..),fun s t ht => ?_⟩
    rcases ht with ht|ht
    · exact (hh s t ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)
    exact (hd s t ht).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)
  intro z _
  obtain ⟨g,hg,he⟩ := h z
  obtain ⟨C,hC,hf⟩ := hg.decay.2 b hb
  refine ⟨{t | ∀ s, f (s,t) = g (s,t)},mem_nhdsWithin_of_mem_nhds he,C,hC,fun s t ht => ?_⟩
  rw [ht s]
  exact hf () (s,t)

lemma Good.slice (h : Good f) (z : ℝ) : MemLp (fun s => f (s,z)) 2 := by
  obtain ⟨g,hg,he⟩ := h z
  have hh : (fun s => f (s,z)) = fun s => g (s,z) := funext he.self_of_nhds
  rw [hh]
  exact (memLp_two_iff_integrable_sq
    (hg.smooth.continuous.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable).mpr
    (hg.decay.sq.slice z)

lemma Good.on_strips (h : Good f) : OnStrips f := by
  intro T _
  obtain ⟨C,hC,hb⟩ := h.local_bound one_pos (isCompact_Icc (a:=-T) (b:=T))
  have hi : MemLp (fun s : ℝ => exp (-1*|s|)) 2 := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,← mul_assoc,
      show (2:ℝ)*(-1) = -2 by ring] using (exp_abs_int (b:=2) (by norm_num))
  rw [band_prod]
  have hi' : MemLp (fun x : Pt => exp (-1*|x.1|)) 2 (volume.prod (volume.restrict (Ioo (-T) T))) := by
    have hq : MemLp (fun _ => (1:ℝ)) 2 (volume.restrict (Ioo (-T) T)) := memLp_const _
    exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable.comp_fst).mpr
      (by simpa only [one_pow,mul_one] using hi.integrable_sq.mul_prod hq.integrable_sq)
  apply (hi'.const_mul C).of_le h.smooth.continuous.aestronglyMeasurable
  rw [← band_prod]
  filter_upwards [ae_restrict_mem (show MeasurableSet (band T) from
    measurableSet_lt continuous_snd.abs.measurable measurable_const)] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mul_pos hC (exp_pos _))]
  exact hb x.1 x.2 (Ioo_subset_Icc_self (abs_lt.mp hx))

lemma CompactZ.supp (h : CompactZ f) : ∃ T > 0, ∀ p ∉ band T, f p = 0 := by
  obtain ⟨K,hK,he⟩ := h
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_id'.continuousOn
  refine ⟨|B|+1,by positivity,fun p hp => he p.1 p.2 (fun hn => hp ?_)⟩
  change |p.2| < _
  simpa only [Real.norm_eq_abs] using ((hB p.2 hn).trans (le_abs_self _)).trans_lt (lt_add_one _)

lemma Good.test (hf : Good f) (hs : CompactZ f) : GrowingWeak.Test f := by
  refine ⟨?_,hs.supp⟩
  obtain ⟨T,hT,ht⟩ := hs.supp
  have hm : MeasurableSet (band T) := measurableSet_lt continuous_snd.abs.measurable measurable_const
  have he : (band T).indicator f = f := indicator_eq_self.mpr (fun {p} hp =>
    Classical.byContradiction fun hn => hp (ht p hn))
  exact he ▸ (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (hf.on_strips T hT)

lemma compactZ (hp : compactLine p) (f : Field) : CompactZ (transverse p*f) :=
  ⟨tsupport p,hp.2,fun _ _ hz => by rw [Pi.mul_apply,transverse,
    image_eq_zero_of_notMem_tsupport hz,zero_mul]⟩

lemma Good.cut (hf : Good f) (hp : compactLine p) : GrowingWeak.Test (transverse p*f) :=
  (hf.mul_left (transverse_growth hp)).test (compactZ hp _)

end Tangential.MovingTest

