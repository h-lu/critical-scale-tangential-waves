module
public import Proofs.MovingTest.Reduced

/-! Integrability of scalar local coefficients against rapidly decreasing tests. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R V : Field} {u : Jet} {p q d e : Line} {η : ℝ}

lemma weighted (hp : LocallyIntegrable p volume) (hf : Good f) (hs : CompactZ f) :
    Integrable (transverse p * f) := by
  obtain ⟨K,hK,he⟩ := hs
  obtain ⟨C,hC,hb⟩ := hf.local_bound one_pos hK
  have hi := ((hp.integrableOn_isCompact hK).integrable_indicator hK.measurableSet).abs
  have hd := ((exp_abs_int one_pos).mul_const C).mul_prod hi
  refine hd.mono' (hp.aestronglyMeasurable.comp_snd.mul hf.smooth.continuous.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖p x.2 * f (x.1,x.2)‖ ≤ exp (-1 * |x.1|) * C * |K.indicator p x.2|
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hx : x.2 ∈ K
  · rw [indicator_of_mem hx,mul_comm _ C,mul_comm _ |p x.2|]
    exact mul_le_mul_of_nonneg_left (hb _ _ hx) (abs_nonneg _)
  rw [indicator_of_notMem hx,he _ _ hx,abs_zero,mul_zero,mul_zero]

lemma weighted_pair (hp : LocallyIntegrable p volume) (hf : Good f) (hg : Good g) (hs : CompactZ g) :
    Integrable ((transverse p*f)*g) ∧ pair (transverse p*f) g = line p (proj f g) := by
  have hi := weighted hp (hf.mul hg) (hs.left f)
  rw [← mul_assoc] at hi
  refine ⟨hi,(integral_prod_symm _ hi).trans ?_⟩
  rw [proj_symm]
  simp only [line,proj,Pi.mul_apply,transverse,mul_assoc,integral_const_mul]

def driver (V R : Field) (η : ℝ) (q d e : Line) : Field :=
  (1-η) • (transverse q*op V R - (2:ℝ) • (transverse d*dy R) - transverse e*R)

def rhs (V R : Field) (η : ℝ) (u : Jet) :=
  driver V R η (proj R u.1) (speed R u) (extra V R u)

lemma Reduced.rhs_pair (h : Reduced V R η u) (hf : Good f) (hs : CompactZ f) :
    Integrable (rhs V R η u * f) ∧ pair (rhs V R η u) f = forcing V R η u f := by
  have hq := weighted_pair (proj_loc (val h.form) h.axis) (h.axis.operator h.potential) hf hs
  have hd := weighted_pair (speed_loc h.form h.axis) h.axis.y hf hs
  have he := weighted_pair h.loc h.axis hf hs
  constructor
  · simp only [rhs,driver,smul_mul_assoc,sub_mul]
    exact ((hq.1.sub (hd.1.smul (2:ℝ))).sub he.1).smul _
  rw [forcing,← hq.2,← hd.2,← he.2]
  have pe (u f : Field) : pair u f = ∫ x, (u*f) x := rfl
  simp only [pe,rhs,driver,smul_mul_assoc,show ∀ a b : Field, (a-b)*f = a*f-b*f from fun _ _ => sub_mul ..]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  erw [integral_sub' (hq.1.sub (hd.1.smul (2:ℝ))) he.1,
    integral_sub' hq.1 (hd.1.smul (2:ℝ))]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]

end Tangential.MovingTest

