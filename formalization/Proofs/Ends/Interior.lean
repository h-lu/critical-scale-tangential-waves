module
public import Proofs.Ends.Stability

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l e : ℝ} {f g : Field} {q : Line}
structure Inside (l : ℝ) (q : Line) : Prop where
  reg : compactLine q
  off : ∀ z ∉ Ioo 0 l, q =ᶠ[𝓝 z] 0

lemma Inside.diff (h : Inside l q) : Inside l (deriv q) := by
  refine ⟨h.reg.der,fun z hz => ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (h.off _ hz)] with y hy
  change q =ᶠ[𝓝 y] 0 at hy
  rw [hy.deriv_eq]; simp

lemma Inside.int (h : Inside l q) (hf : IntegrableOn f (slab l)) : IntegrableOn (mult f q) (slab l) := by
  obtain ⟨B,hB⟩ := h.reg.2.exists_bound_of_continuous h.reg.1.continuous
  simp only [show mult f q = _ from funext (mult_val f q)]
  exact hf.mul_bdd (c:=B) (h.reg.1.continuous.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun x => hB _)

lemma Inside.limit (h : Inside l q) (hf : IntegrableOn f (slab l))
    {p : ℕ → Line} {a : ℝ} (hp : BoundedLimit p a) :
    Tendsto (fun n => ∫ x in region none, f x*tensor (p n) q x) atTop
      (𝓝 ((∫ x in slab l, mult f q x)*a)) := by
  have hh := tensor_limit (t:=some l) (h.int hf) hp (BoundedLimit.const 1)
  rw [mul_one] at hh
  refine hh.congr (fun n => ?_)
  rw [region,region,Measure.restrict_univ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=slab l)
      (f:=fun x => f x*tensor (p n) q x) (fun x hx => by
        simp [tensor,(h.off x.2 hx).eq_of_nhds])]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mult_val,tensor]
  ring

lemma Inside.x (h : Inside l q) (hl : 0 < l)
    (hf : IntPartial (some (2*l)) (1,0) f g) :
    (∫ x in slab l, mult g q x) = 0 := by
  have h₁ := h.limit (hf.derL1.mono_set (slab_sub hl)) cutoff_lim
  have h₂ := (h.limit (hf.valL1.mono_set (slab_sub hl)) cutoff_der_lim).neg
  simp_rw [partial_x_test (t:=none) hf.weak trivial trivial (cutoff_compact _) h.reg] at h₁
  simpa using tendsto_nhds_unique h₁ h₂

lemma Inside.y (h : Inside l q) (hl : 0 < l)
    (hf : IntPartial (some (2*l)) (0,1) f g) :
    (∫ x in slab l, mult g q x) = -(∫ x in slab l, mult f (deriv q) x) := by
  have h₁ := h.limit (hf.derL1.mono_set (slab_sub hl)) cutoff_lim
  have h₂ := (h.diff.limit (hf.valL1.mono_set (slab_sub hl)) cutoff_lim).neg
  simp_rw [partial_y_test (t:=none) hf.weak trivial trivial (cutoff_compact _) h.reg] at h₁
  simpa using tendsto_nhds_unique h₁ h₂

def cut (l e : ℝ) : Line := fun y => ramp e y + ramp e (l-y) - 1

lemma cut_der (l e y : ℝ) : deriv (cut l e) y = deriv (ramp e) y - deriv (ramp e) (l-y) := by
  have ha := (ramp_reg e).differentiable (by simp)
  have hd := ((ha (l-y)).hasDerivAt.comp y ((hasDerivAt_id' _).const_sub l))
  have h := (((ha y).hasDerivAt.add hd).sub_const 1).deriv
  rw [mul_neg_one,← sub_eq_add_neg] at h
  exact h

lemma cut_inside (he : 0 < e) (hl : 2*e < l) : Inside l (cut l e) := by
  have h₀ (z) (hz : z ∉ Ioo (e/4) (l-e/4)) : cut l e z = 0 := by
    rcases le_or_gt z (e/4) with h|h
    · rw [cut,ramp_left he h,ramp_right he (by linarith)]; ring
    have hh := le_of_not_gt (fun hh => hz ⟨h,hh⟩)
    rw [cut,ramp_right he (by linarith),ramp_left he (by linarith)]; ring
  refine ⟨⟨((ramp_reg e).add ((ramp_reg e).comp (contDiff_const.sub contDiff_id))).sub
    contDiff_const,HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:=e/4) (b:=l-e/4)) ?_⟩,?_⟩
  · exact fun z hz => Ioo_subset_Icc_self (by_contra fun hn => hz (h₀ z hn))
  intro z hz
  have hm : z ∉ Icc (e/4) (l-e/4) := fun h => hz ⟨by linarith [h.1],by linarith [h.2]⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with t ht
  exact h₀ t (fun h => ht (Ioo_subset_Icc_self h))

end Tangential.Ends
