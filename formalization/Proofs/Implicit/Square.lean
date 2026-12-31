module
public import Proofs.Implicit.Regular
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.OfScalars

/-! Change from a signed amplitude to its square. The germ obtained
below is real analytic on both sides of the origin. -/
public noncomputable section
namespace Tangential
open Filter FormalMultilinearSeries
open scoped Topology NNReal
variable {f : ℝ → ℝ}

lemma even_series {b : ℕ → ℝ} {x y : ℝ}
    (h : HasSum (fun n => x^n*b n) y) (h' : HasSum (fun n => (-x)^n*b n) y) :
    HasSum (fun n => (x^2)^n*b (2*n)) y := by
  let g : ℕ → ℝ := fun n => (1/2)*(x^n*b n + (-x)^n*b n)
  have hg : HasSum g y := by
    convert (h.add h').mul_left (1/2:ℝ) using 1
    ring
  have he : (fun n => g (2*n)) = fun n => (x^2)^n*b (2*n) := by
    funext n
    simp only [g,pow_mul,neg_sq]
    ring
  have ho : HasSum (fun n => g (2*n+1)) 0 := by
    have eq : (fun n => g (2*n+1)) = fun _ => (0:ℝ) := by
      funext n
      simp only [g,pow_succ,pow_mul]
      ring
    rw [eq]; exact hasSum_zero
  have hs := (hg.summable.comp_injective (i:=fun n : ℕ => 2*n)
    (fun _ _ h => Nat.mul_left_cancel (by decide : (0:ℕ)<2) h)).hasSum
  change HasSum (fun n => g (2*n)) _ at hs
  have eq := (HasSum.even_add_odd (f:=g) hs ho).unique hg
  rw [add_zero] at eq
  rw [← he,← eq]
  exact hs

theorem analytic_even_square (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), f (-x) = f x) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), f x = F (x^2) := by
  obtain ⟨p,hp⟩ := ha
  let b := fun n => p.coeff (2*n)
  let q := ofScalars ℝ b
  have hh := hp.eventually_hasSum
  simp only [apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] at hh
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id.neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 (-0)))
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun n => (x^2)^n*b n) (f x) := by
    filter_upwards [hh,hn.eventually hh,he] with x hx hneg heq
    rw [heq] at hneg
    exact even_series hx hneg
  obtain ⟨x,hx,hpos⟩ := ((hs.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
    (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  change 0 < x at hpos
  let r : ℝ≥0 := ⟨x^2,sq_nonneg _⟩
  have hr : 0 < r := sq_pos_of_pos hpos
  have hq : 0 < q.radius := by
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) (q.le_radius_of_summable ?_)
    simp only [q,ofScalars_norm]
    simpa only [r,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos hpos,
      mul_comm (|b _|)] using! hx.summable.norm
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall hq).analyticAt,?_⟩
  filter_upwards [hs] with z hz
  simpa only [FormalMultilinearSeries.sum,q,apply_eq_pow_smul_coeff,coeff_ofScalars,smul_eq_mul]
    using hz.tsum_eq.symm

lemma analytic_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ → E} (h : AnalyticAt ℝ u 0) :
    ∃ r : ℝ → E, AnalyticAt ℝ r 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), u x = u 0 + x • r x := by
  obtain ⟨r,hr,he⟩ := h.exists_eventuallyEq_sum_add_pow_mul 1
  exact ⟨r,hr,by simpa using he⟩

lemma analytic_odd_square {d : ℝ} (ha : AnalyticAt ℝ f 0) (hd : HasDerivAt f d 0)
    (ho : ∀ᶠ x in 𝓝 (0:ℝ), f (-x) = -f x) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = d ∧ ∀ᶠ x in 𝓝 (0:ℝ), f x = x*F (x^2) := by
  have hz : f 0 = 0 := eq_zero_of_neg_eq (by simpa using ho.self_of_nhds.symm)
  obtain ⟨r,hr,he⟩ := analytic_first ha
  simp only [hz,zero_add,smul_eq_mul] at he
  have h0 : r 0 = d := by
    have hh := ((hasDerivAt_id' (0:ℝ)).fun_mul hr.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    simpa using hh.unique hd
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id.neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 (-0)))
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), r (-x) = r x := by
    filter_upwards [he,hn.eventually he,ho] with x hx hy h
    by_cases h' : x = 0
    · simp [h']
    rw [hy,hx,neg_mul,neg_inj] at h
    exact mul_left_cancel₀ h' h
  obtain ⟨F,hF,h⟩ := analytic_even_square hr hev
  have h' := h.self_of_nhds
  rw [zero_pow (by decide : 2 ≠ 0),h0] at h'
  refine ⟨F,hF,h'.symm,?_⟩
  filter_upwards [he,h] with x hx hy
  rw [hx,hy]

end Tangential
