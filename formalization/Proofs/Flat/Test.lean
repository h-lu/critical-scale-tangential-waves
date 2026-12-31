module
public import Proofs.Flat.Shift

/-! Differentiation against a translated test function. Its support
over a bounded time interval is contained in one compact set. -/
public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma shifted_test {S : Set Pt} {φ : Field} (hφ : testOn S φ) (s : ℝ) :
    testOn (slide s ⁻¹' S) (φ ∘ slide s) := by
  refine ⟨hφ.1.comp (slide_smooth _),?_,
    (tsupport_comp_subset_preimage _ (slide_smooth _).continuous).trans
      (preimage_mono hφ.2.2)⟩
  have he : slide s = ⇑(Homeomorph.addRight ((s,0):Pt)) := by
    ext <;> simp [slide]
  rw [he]
  exact hφ.2.1.comp_homeomorph _

lemma test_dominated {g : Field} (hg : Continuous g) (hk : HasCompactSupport g) (u : M)
    (s : ℝ) : ∃ B : Field, Integrable B (μ D) ∧
      ∀ p t, t ∈ Icc (s-1) (s+1) → ‖g (slide (-t) p)*u p‖ ≤ B p := by
  let K := (fun q : ℝ × Pt => slide q.1 q.2) '' (Icc (s-1) (s+1) ×ˢ tsupport g)
  have hc : IsCompact K := (isCompact_Icc.prod hk.isCompact).image (by unfold slide; fun_prop)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hg
  refine ⟨K.indicator (fun p => B*‖u p‖),?_,fun p t ht => ?_⟩
  · exact (integrable_indicator_iff hc.measurableSet).mpr ((((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hc).norm.const_mul
      B)
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hn : slide (-t) p ∉ tsupport g := fun e => hp
    ⟨(t,slide (-t) p),⟨ht,e⟩,by simp⟩
  rw [indicator_of_notMem hp,image_eq_zero_of_notMem_tsupport hn,zero_mul,norm_zero]

lemma test_pair (u : M) (φ : Test D) (s : ℝ) :
    ⟪(testL φ).toLp _,T s u⟫ = ∫ p in D, φ.val (slide (-s) p)*u p := by
  rw [real_inner_comm,adj,real_inner_comm]
  exact inner_eq (T_rep (testL φ).coeFn_toLp _) EventuallyEq.rfl

lemma test_deriv (u : M) (φ : Test D) (s : ℝ) :
    HasDerivAt (fun t => ⟪(testL φ).toLp _,T t u⟫)
      (-(∫ p in D, dx φ.val (slide (-s) p)*u p)) s := by
  let F (t : ℝ) (p : Pt) := φ.val (slide (-t) p)*u p
  let G (t : ℝ) (p : Pt) := -(dx φ.val (slide (-t) p)*u p)
  have hd := dx_smooth φ.property.1
  obtain ⟨B,hB,hb⟩ := test_dominated hd.continuous
    (Trace.compact_x (φ.property.1.of_le (by simp)) φ.property.2.1) u s
  have hf (t) : Integrable (F t) (μ D) :=
    (testL (S:=D) ⟨_,shifted_test φ.property (-t)⟩).integrable_mul (Lp.memLp u)
  have hh : HasDerivAt (fun t => ∫ p, F t p ∂μ D) (∫ p, G s p ∂μ D) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=F) (F':=G) (bound:=B) (Icc_mem_nhds (sub_lt_self s one_pos) (lt_add_one s))
      (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (hf s) ?_
      (Eventually.of_forall fun p t ht => by unfold G; rw [norm_neg]; exact hb p t ht) hB ?_).2
    · exact (((hd.continuous.comp (slide_smooth (-s)).continuous).aestronglyMeasurable.mul
        (Lp.memLp u).aestronglyMeasurable)).neg
    filter_upwards with p t _
    have h := slice_x (φ.property.1.differentiable (by simp)) (slide (-t) p)
    have he := (h.comp t (((hasDerivAt_id' t).neg).const_add p.1)).mul_const (u p)
    simpa only [Function.comp_def,slide,Pi.neg_apply,mul_neg_one,neg_mul,F,G] using he
  simp only [G,integral_neg] at hh
  simp_rw [test_pair]
  exact hh

end Tangential.Wall.Flat
