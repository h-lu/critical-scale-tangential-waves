module
public import Proofs.PhaseEven.Flat

/-! The fourth-order factor controls the full differential across zero, uniformly in auxiliary directions. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

def root (z : ℝ × E) := (√(2*z.1),z.2)

omit [NormedSpace ℝ E] in
lemma root_cont : Continuous (root (E:=E)) :=
  ((continuous_const.mul continuous_fst).sqrt.prodMk continuous_snd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma root_axis (ht : x.1 ≤ 0) : root x = (0,x.2) := by
  simp only [root,sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two ht)]

lemma zero_diff (x : ℝ × E) (ht : x.1 ≤ 0)
    (hc : DifferentiableAt ℝ g (root x))
    (he : f =ᶠ[𝓝 (root x)] fun z => z.1^4*g z) :
    fderiv ℝ f (root x) = 0 := by
  rw [he.fderiv_eq,(((hasFDerivAt_fst (𝕜:=ℝ) (p:=root x)).pow 4).fun_mul hc.hasFDerivAt).fderiv]
  simp [root_axis ht]

omit [NormedSpace ℝ E] in
lemma root_bound (x : ℝ × E) (z : ℝ × E) (hx : x.1 ≤ 0) :
    |(root z).1^4| ≤ 4*‖z-x‖^2 := by
  rcases le_total z.1 0 with hn|hp
  · rw [root_axis hn]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,abs_zero]
    positivity
  have he : z.1 ≤ ‖z-x‖ := by
    rw [Prod.norm_def]
    exact (show z.1 ≤ z.1 - x.1 by linarith only [hx]).trans
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact le_max_left ..))
  rw [root,show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (mul_nonneg zero_le_two hp),
    abs_of_nonneg (sq_nonneg _),mul_pow]
  norm_num
  exact pow_le_pow_left₀ hp he 2

lemma zero_lift (ht : x.1 ≤ 0) (hc : ContinuousAt g (root x))
    (he : f =ᶠ[𝓝 (root x)] fun z => z.1^4*g z) :
    HasFDerivAt (lift f) (0 : ℝ × E →L[ℝ] ℝ) x := by
  let C := |g (root x)| + 1
  have hC : 0 < C := by unfold C; positivity
  have he' : lift f =ᶠ[𝓝 x] fun z => (root z).1^4*g (root z) :=
    he.comp_tendsto (root_cont.tendsto x)
  have hx : lift f x = 0 := by
    rw [he'.eq_of_nhds,root_axis ht]; simp
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hh : ∀ᶠ z in 𝓝 x, 4*‖z-x‖*C ≤ ε := by
    have h0 : ContinuousAt (fun z => 4*‖z-x‖*C) x := by fun_prop
    exact h0.eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [hh,he',(hc.comp (root_cont.continuousAt (x:=x))).abs.eventually
    (ge_mem_nhds (lt_add_one _))] with z hz hv hg
  rw [hx,hv,sub_zero,zero_apply,sub_zero,Real.norm_eq_abs,abs_mul]
  change |g (root z)| ≤ C at hg
  refine (mul_le_mul (root_bound x z ht) hg (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 4*‖z-x‖*C*‖z-x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end Tangential.PhaseEven
