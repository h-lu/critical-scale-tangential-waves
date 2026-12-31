module
public import Proofs.Tangent.Motion

/-! A quantitative boundary point estimate with a quadratic
comparison function on the final unit of a half-period. -/
public noncomputable section
namespace Tangential.Tangent
open Set Filter
open scoped Topology
variable {b L s : ℝ} {f : Field}

lemma boundary (hb : 0 < b) (hb' : b ≤ 1) (hf : ContDiff ℝ 2 f)
    (hu : ∀ x : Pt, L-1 ≤ x.1 → x.1 ≤ L → f x ≤ 1)
    (hl : ∀ x : Pt, L-1 ≤ x.1 → x.1 ≤ L → 0 < f x → 4*b*f x ≤ lap f x)
    (he : f (L,s) = 1) : b ≤ dx f (L,s) := by
  let g : Line := fun t => 1+b*((t-L)+(t-L)^2)
  have hd (t : ℝ) : HasDerivAt g (b*(1+2*(t-L))) t := by
    have ht := (hasDerivAt_id' t).sub_const L
    convert ((ht.add (ht.pow 2)).const_mul b).const_add 1 using 1
    norm_num
  have hD : deriv g = fun t => b*(1+2*(t-L)) := funext fun t => (hd t).deriv
  have hh (t : ℝ) : deriv (deriv g) t = 2*b := by
    rw [hD]
    exact (((((hasDerivAt_id' t).sub_const L).const_mul 2).const_add 1).const_mul b).deriv.trans
      (by ring)
  have h₀ (t : ℝ) : 1/2 ≤ g t := by
    unfold g
    nlinarith only [hb',mul_nonneg hb.le (sq_nonneg (t-L+1/2))]
  have h₁ : g L = 1 := by simp [g]
  have h₂ : g (L-1) = 1 := by unfold g; ring
  have hg : ContDiff ℝ 2 (liftLine g) := contDiff_line (by unfold g; fun_prop)
  have hk : ContDiff ℝ 2 (f-liftLine g) := hf.sub hg
  have hm (p : Pt) (hp : p ∈ strip (L-1) L) : (f-liftLine g) p ≤ 0 := by
    refine compare_nonpos (closed_strip _ _) hk.continuous.continuousOn
      (fun _ _ => hk.contDiffAt) ⟨1,fun x hx => ?_⟩ ?_ ?_ p hp
    · change f x - g x.1 ≤ _
      linarith only [hu x hx.1 hx.2,h₀ x.1]
    · intro x hx hn
      change f x - g x.1 ≤ 0
      have hh' := hu x hx.1 hx.2
      rcases hx.1.eq_or_lt with hl|hl
      · rw [← hl,h₂]; exact sub_nonpos.mpr hh'
      rcases hx.2.eq_or_lt with hr|hr
      · rw [hr,h₁]; exact sub_nonpos.mpr hh'
      exact False.elim (hn (in_strip hl hr))
    intro a ha
    refine ⟨4*b*a,by positivity,fun x hx hx' => ?_⟩
    have hy := interior_subset hx
    change a ≤ f x - g x.1 at hx'
    have hz := hl x hy.1 hy.2 (by linarith only [hx',ha,h₀ x.1])
    rw [lap_sub hf.contDiffAt hg.contDiffAt,lap_line,liftLine,hh]
    linarith only [hz,mul_le_mul_of_nonneg_left (show a+1/2 ≤ f x by
      linarith only [hx',h₀ x.1]) hb.le]
  have hp := (slice_x (hf.differentiable (by decide)) (L,s)).sub (hd L)
  simp only [sub_self,mul_zero,add_zero,mul_one] at hp
  apply sub_nonneg.mp
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hp).1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show L-1 < L by linarith)] with t ht
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,he,h₁,sub_self,sub_zero]
  exact div_nonneg_of_nonpos (hm (t,s) ⟨ht.1.le,ht.2.le⟩) (sub_nonpos.mpr ht.2.le)

end Tangential.Tangent
