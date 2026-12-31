module
public import Proofs.Endpoint.Weight

/-! Recovering the second equivalence from the first by the one-sided derivative rule. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {m C I : ℝ} {D : Line}

def model (m C I : ℝ) := 2*C*√(m-I) / lag (m-I)^2
def slopeModel (m C I : ℝ) := -C / weight (m-I) * (1+4/lag (m-I))

lemma near : ∀ᶠ I in 𝓝[<] m, 0 < m-I ∧ 0 < lag (m-I) := by
  filter_upwards [self_mem_nhdsWithin,(lag_limit.comp (distance_limit m)).eventually
    (eventually_gt_atTop 0)] with I hi hl
  exact ⟨sub_pos.mpr hi,hl⟩

lemma derivative_model :
    ∀ᶠ I in 𝓝[<] m, HasDerivAt (model m C) (slopeModel m C I) I := by
  filter_upwards [near] with I hi
  have hd : HasDerivAt (fun t => m-t) (-1) I := (hasDerivAt_id' I).const_sub _
  have hl : HasDerivAt (fun t => lag (m-t)) (1/(m-I)) I := by
    simp only [lag,one_div,log_inv]
    simpa only [neg_div,neg_neg,one_div] using! (hd.log hi.1.ne').neg
  have hs := (hd.sqrt hi.1.ne').const_mul (2*C)
  have hx := hs.div (hl.pow 2) (pow_ne_zero _ hi.2.ne')
  convert hx using 1
  · rfl
  simp only [slopeModel,weight,Pi.pow_apply,Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
  have hp := hi.1
  have hq := hi.2
  have hh := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  ring

lemma model_limit : Tendsto (model m C) (𝓝[<] m) (𝓝 0) := by
  have hs := ((distance_limit m).mono_right nhdsWithin_le_nhds).sqrt.const_mul (2*C)
  have ht := lag_limit.comp (distance_limit m)
  unfold model
  simp only [sq]
  apply hs.div_atTop
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with I hi
  exact le_mul_of_one_le_left (zero_le_one.trans hi) hi

lemma model_ratio (hc : 0 < C)
    (h : Tendsto (fun I => weight (m-I) * (-deriv D I)) (𝓝[<] m) (𝓝 C)) :
    Tendsto (fun I => deriv D I / (-C / weight (m-I))) (𝓝[<] m) (𝓝 1) := by
  have he := h.div_const C
  rw [div_self hc.ne'] at he
  refine he.congr fun I => ?_
  rw [div_div_eq_mul_div]
  ring

theorem equivalents (hc : 0 < C)
    (hd : ∀ᶠ I in 𝓝[<] m, DifferentiableAt ℝ D I)
    (hl : Tendsto D (𝓝[<] m) (𝓝 (D m)))
    (h : Tendsto (fun I => weight (m-I) * (-deriv D I)) (𝓝[<] m) (𝓝 C)) :
    EquivalentAt (deriv D) (fun I => -C / weight (m-I)) (𝓝[<] m) ∧
    EquivalentAt (fun I => D I - D m) (model m C) (𝓝[<] m) := by
  have he := model_ratio hc h
  refine ⟨⟨?_,he⟩,?_,?_⟩
  · filter_upwards [near] with I hi
    exact div_ne_zero (neg_ne_zero.mpr hc.ne')
      (mul_ne_zero (sqrt_pos.mpr hi.1).ne' (pow_ne_zero _ hi.2.ne'))
  · filter_upwards [near] with I hi
    exact (div_pos (mul_pos (mul_pos zero_lt_two hc) (sqrt_pos.mpr hi.1)) (pow_pos hi.2 _)).ne'
  have h₁ : ∀ᶠ I in 𝓝[<] m, HasDerivAt (fun I => D I - D m) (deriv D I) I :=
    hd.mono fun _ hi => hi.hasDerivAt.sub_const _
  have h₂ : ∀ᶠ I in 𝓝[<] m, slopeModel m C I ≠ 0 := by
    filter_upwards [near] with I hi
    have ha := hi.1
    have hb := hi.2
    unfold slopeModel weight
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hc.ne') (by positivity)) (by positivity)
  refine HasDerivAt.lhopital_zero_nhdsLT h₁ derivative_model h₂ ?_ model_limit ?_
  · simpa only [sub_self] using hl.sub_const (D m)
  have hr := ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop
    (lag_limit.comp (distance_limit m))).const_add 1
  rw [add_zero] at hr
  have hw := he.div hr one_ne_zero
  rw [div_one] at hw
  exact hw.congr fun x => div_div _ _ _

end Tangential.PulseEnd
