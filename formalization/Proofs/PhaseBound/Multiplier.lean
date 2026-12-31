module
public import Proofs.PhaseBound.Estimates

/-! Small powers, constant factors and reciprocals bounded away from zero. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

lemma constant [Closed D P] {c : ℝ → ℝ} (h : P (fun t _ => c t)) :
    Jets D P (fun t _ => c t) := by
  intro n
  induction n with
  | zero => exact ⟨Eventually.of_forall fun _ _ _ => contDiffAt_const,h⟩
  | succ n ih =>
    refine ⟨ih,fun v => (Tier.zero n).congr ?_⟩
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => by
      simp [PhaseBound.diff]

lemma scalar {c : ℝ → ℝ} (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), |c t| ≤ C*t^n) :
    Bounded D n (fun t _ => c t) := by
  obtain ⟨C,hC,h⟩ := h
  apply constant
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht x _
  simpa [weight] using ht

lemma const (D : Domain E) (r : ℝ) : Bounded D 0 (fun _ _ => r) :=
  scalar ⟨|r|+1,by positivity,Eventually.of_forall fun _ => by simp⟩

lemma powers (D : Domain E) (n : ℕ) : Bounded D n (fun t _ => t^n) := by
  apply scalar
  refine ⟨1,one_pos,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [abs_of_pos (show 0 < t from ht)]

lemma parameter (D : Domain E) : Bounded D 0 (fun t _ => t) := by
  apply scalar
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Wall.Jet.small_one] with t ht
  simpa [abs_of_pos ht.1] using ht.2

lemma Moderate.const_mul (h : Moderate D n f) (a : ℝ) :
    Moderate D n (fun t => a • f t) := by
  simpa only [zero_add] using! (const D a).moderate.mul h
lemma Rapid.const_mul (h : Rapid D n f) (a : ℝ) :
    Rapid D n (fun t => a • f t) := by
  simpa only [zero_add] using! (const D a).moderate.times h
lemma Rapid.power (h : Rapid D 0 f) (n : ℕ) : Rapid D n (fun t => t^n • f t) := by
  simpa only [add_zero] using! (powers D n).moderate.times h

lemma Moderate.inv (h : Moderate D 0 f)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, 1/2 ≤ f t x) :
    Moderate D 0 (f⁻¹) := by
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, 0 < f t x :=
    hb.mono fun _ ht x hx => lt_of_lt_of_le (by norm_num) (ht x hx)
  intro n
  induction n with
  | zero =>
    refine ⟨?_,0,le_rfl,2,two_pos,?_⟩
    · filter_upwards [h.reg,hn] with t ht hp x hx
      exact (ht x hx).inv (hp x hx).ne'
    filter_upwards [hb,hn] with t ht hp x hx
    simp only [Pi.inv_apply,abs_inv,abs_of_pos (hp x hx),weight,mul_one,pow_zero,
      zero_mul,exp_zero]
    rw [inv_le_comm₀ (hp x hx) two_pos,← one_div]
    exact ht x hx
  | succ n ih =>
    refine ⟨ih,fun v => ?_⟩
    have hi : Tier D (Growth D 0) n (f⁻¹ * f⁻¹ * diff v f) :=
      (ih.product ih Growth.mul).product (h.next v n) Growth.mul
    refine ((Tier.zero n).sub hi).congr ?_
    filter_upwards [h.reg,h.reg.differentiable,hn] with t ht hd hp x hx
    filter_upwards [hd x hx,(ht x hx).continuousAt.eventually (lt_mem_nhds (hp x hx))]
      with y hy hz
    have he := ((hasDerivAt_inv hz.ne').comp_hasFDerivAt y hy.hasFDerivAt).fderiv
    change 0 - (f t y)⁻¹ * (f t y)⁻¹ * fderiv ℝ (f t) y v =
      fderiv ℝ ((fun z : ℝ => z⁻¹) ∘ f t) y v
    rw [he,smul_apply,smul_eq_mul,← sq,inv_pow]
    ring

end Tangential.PhaseBound
