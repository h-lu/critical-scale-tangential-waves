module
public import Proofs.PhaseBound.Multiplier

/-! Passing estimates through a cutoff and gaining powers away from the shrinking physical tube. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

def Supported (D H : Domain E) (f : ℝ → E → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, x ∉ H.set t → f t =ᶠ[𝓝 x] 0

lemma zero_next (v : E) (hf : f t =ᶠ[𝓝 p] 0) : diff v f t =ᶠ[𝓝 p] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with y hy
  simp [PhaseBound.diff,hy.fderiv_eq]

lemma Moderate.extend (h : Moderate H n f) (hn : H.normal = D.normal)
    (hs : Supported D H f) : Moderate D n f := by
  intro m
  induction m generalizing f with
  | zero =>
    obtain ⟨a,ha,C,hC,hb⟩ := h.base
    refine ⟨?_,a,ha,C,hC,?_⟩
    · filter_upwards [h.reg,hs] with t ht he x hx
      by_cases hh : x ∈ H.set t
      · exact ht x hh
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (he x hx hh)
    filter_upwards [hb,hs,self_mem_nhdsWithin] with t ht he hp x hx
    by_cases hh : x ∈ H.set t
    · simpa only [weight,hn] using ht x hh
    rw [(he x hx hh).eq_of_nhds,Pi.zero_apply,abs_zero]
    exact (mul_pos hC (weight_pos D n a hp x)).le
  | succ m ih =>
    refine ⟨ih h hs,fun v => ih (h.next v) ?_⟩
    exact hs.mono fun _ ht x hx hh => zero_next v (ht x hx hh)

def Away (D : Domain E) (r : ℝ) (f : ℝ → E → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, |√t * D.normal x| < r → f t =ᶠ[𝓝 x] 0

lemma gain (hr : 0 < r) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 < t → ∀ y : ℝ, r ≤ |√t*y| → 1 ≤ C * exp |y| * t^n := by
  obtain ⟨B,hB,hb⟩ := Wall.Expansion.weight one_pos (2*n)
  refine ⟨B/r^(2*n),by positivity,fun t ht y hy => ?_⟩
  have hw := hb y
  rw [neg_mul,one_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hw
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hy
  have hp := pow_le_pow_left₀ hr.le (hy.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))) (2*n)
  rw [mul_pow,show (√t)^(2*n) = t^n by rw [pow_mul,sq_sqrt ht.le]] at hp
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_le_div (by positivity)]
  exact hp.trans ((mul_le_mul_of_nonneg_left hw (pow_nonneg ht.le _)).trans_eq (by ring))

lemma Moderate.away (h : Moderate D 0 f) (hr : 0 < r) (hs : Away D r f)
    (n : ℕ) : Moderate D n f := by
  obtain ⟨B,hB,hg⟩ := gain hr n
  intro m
  induction m generalizing f with
  | zero =>
    obtain ⟨a,ha,C,hC,hb⟩ := h.base
    refine ⟨h.reg,a+1,by positivity,C*B,by positivity,?_⟩
    filter_upwards [hb,hs,self_mem_nhdsWithin] with t ht he hp x hx
    rcases lt_or_ge |√t*D.normal x| r with hh|hh
    · rw [(he x hx hh).eq_of_nhds,Pi.zero_apply,abs_zero]
      exact (mul_pos (mul_pos hC hB) (weight_pos D n _ hp x)).le
    refine (ht x hx).trans ((le_mul_of_one_le_right (mul_pos hC (weight_pos D 0 a hp x)).le
      (hg t hp _ hh)).trans_eq ?_)
    rw [weight,weight,add_mul,exp_add,one_mul]
    ring
  | succ m ih =>
    refine ⟨ih h hs,fun v => ih (h.next v) ?_⟩
    exact hs.mono fun _ ht x hx hh => zero_next v (ht x hx hh)

end Tangential.PhaseBound
