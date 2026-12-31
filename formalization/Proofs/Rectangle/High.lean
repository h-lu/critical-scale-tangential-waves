module
public import Proofs.Rectangle.Project

/-! The high kinetic modes have a uniform lower bound. All projections
are finite. The approximation is used only to let their error tend to zero. -/
public noncomputable section
namespace Tangential.Rect
open Real Finset Set
variable {ι : Type} {r : ι → Idx} {s : Finset ι} {f : Field} {k : ℝ}

lemma M_split (hr : InjOn r s) (hf : Continuous f) :
    M f f = M (proj s r f) (proj s r f) + M (f-proj s r f) (f-proj s r f) := by
  have he := M_sq (proj_smooth s r f).continuous (hf.sub (proj_smooth s r f).continuous)
  have h : M (proj s r f) (f-proj s r f) = 0 := M_perp hr hf _
  rw [add_sub_cancel,h,mul_zero,add_zero] at he
  exact he

lemma K_split (hr : InjOn r s) (hf : ContDiff ℝ 2 f) (k : ℝ) :
    K k f f = K k (proj s r f) (proj s r f) + K k (f-proj s r f) (f-proj s r f) := by
  have he := K_sq (k:=k) (g:=f-proj s r f) (proj_smooth s r f) (hf.sub (proj_smooth s r f))
  have h : K k (proj s r f) (f-proj s r f) = 0 := K_perp hr hf _
  rw [add_sub_cancel,h,mul_zero,add_zero] at he
  exact he

lemma approx_proj (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Idx, M (f-proj s id f) (f-proj s id f) ≤ ε^2 := by
  obtain ⟨g,hg,he⟩ := approximate hf hε
  obtain ⟨s,hs⟩ := hg.finite
  let p := proj s id f
  have hr : InjOn (id : Idx → Idx) s := injOn_id _
  have hc : Continuous p := (proj_smooth ..).continuous
  have hd := hf.sub hc
  have h₁ : M p (f-p) = 0 := M_perp hr hf _
  have h₂ : M g (f-p) = 0 := hs _ hd (fun i hi => M_rem hr hf hi)
  have h₃ : M (p-g) (f-p) = 0 := by rw [M_sub hc hg.continuous hd,h₁,h₂,sub_zero]
  have h₄ := M_sq (hc.sub hg.continuous) hd
  rw [show p-g+(f-p)=f-g by abel,h₃] at h₄
  refine ⟨s,?_⟩
  change M (f-p) (f-p) ≤ _
  linarith only [M_pos (p-g),h₄,he]

theorem kinetic_high (hf : ContDiff ℝ 2 f)
    (hz : ∀ i, val k i < 81/4 → M (e i) f = 0) : 81/4*M f f ≤ K k f f := by
  by_contra! h
  let q := 81/4*M f f-K k f f
  have hq : 0 < q := sub_pos.mpr h
  obtain ⟨s,hs⟩ := approx_proj hf.continuous (sqrt_pos.mpr
    (show 0 < q/100 by positivity))
  rw [sq_sqrt (by positivity)] at hs
  have hr : InjOn (id : Idx → Idx) s := injOn_id _
  have hp : 81/4*M (proj s id f) (proj s id f) ≤ K k (proj s id f) (proj s id f) := by
    rw [proj,M_comb_sq hr,K_comb_sq hr,mul_sum]
    apply sum_le_sum
    intro i _
    rcases lt_or_ge (val k i) (81/4) with hi|hi
    · simp [coef,hz i hi]
    rw [mul_comm (81/4)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  dsimp only [q] at hs
  linarith only [h,hs,hp,M_split hr hf.continuous,K_split hr hf k,K_pos k (f-proj s id f)]

lemma tail_high (hf : ContDiff ℝ 2 f) (hr : InjOn r s)
    (hs : ∀ i, val k i < 81/4 → ∃ j ∈ s, r j = i) :
    81/4 * M (f-proj s r f) (f-proj s r f) ≤ K k (f-proj s r f) (f-proj s r f) := by
  refine kinetic_high (hf.sub (proj_smooth ..)) fun i hi => ?_
  obtain ⟨j,hj,rfl⟩ := hs i hi
  exact M_rem hr hf.continuous hj

end Tangential.Rect
