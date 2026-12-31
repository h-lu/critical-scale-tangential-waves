module
public import Proofs.Endpoint.Weight

/-! Local scaling of the phase derivative at any global minimum of the action ceiling. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def along (m z I t : ℝ) := z + √(m-I)*t
def prefactor (J : Line) (G : ℝ → Line) (p : Pt) :=
  G p.1 p.2 * ((J p.2 - p.1) * lag (J p.2 - p.1)^2)
def scaled (m z : ℝ) (G : ℝ → Line) (I t : ℝ) :=
  √(m-I) * (weight (m-I) * G I (along m z I t))

structure Profile (J : Line) (G : ℝ → Line) (m z A : ℝ) : Prop extends Minimum J m z where
  pos : 0 < A
  limit : Tendsto (prefactor J G) ((𝓝[<] m) ×ˢ 𝓝 z) (𝓝 A)
  reg : ∀ᶠ I in 𝓝[<] m, Continuous (G I) ∧ ∀ y, 0 ≤ G I y

variable {J : Line} {G : ℝ → Line} {m z A I t y : ℝ}

lemma along_limit (m z t : ℝ) : Tendsto (fun I => along m z I t) (𝓝[<] m) (𝓝 z) := by
  have hh := ((((distance_limit m).mono_right nhdsWithin_le_nhds).sqrt).mul_const t).const_add z
  simpa only [sqrt_zero,zero_mul,add_zero,along] using hh

lemma along_identity (h : Minimum J m z) (hi : I < m) (t : ℝ) :
    (J (along m z I t)-I)/(m-I) = 1 + quotient J z (along m z I t) * t^2 := by
  have hq := h.factor (along m z I t)
  have he : (along m z I t-z)^2 = (m-I)*t^2 := by
    rw [along,add_sub_cancel_left,mul_pow,sq_sqrt (sub_nonneg.mpr hi.le)]
  rw [he] at hq
  rw [div_eq_iff (sub_pos.mpr hi).ne']
  linarith only [hq]

lemma spread (h : Minimum J m z) :
    Tendsto (fun p : Pt => J p.2-p.1) ((𝓝[<] m) ×ˢ 𝓝 z) (𝓝[>] 0) := by
  have hi : Tendsto Prod.fst ((𝓝[<] m) ×ˢ 𝓝 z) (𝓝[<] m) := tendsto_fst
  have hy : Tendsto Prod.snd ((𝓝[<] m) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh := ((h.smooth.continuous.tendsto z).comp hy).sub (hi.mono_right nhdsWithin_le_nhds)
    rw [h.value,sub_self] at hh
    exact hh
  filter_upwards [hi.eventually self_mem_nhdsWithin] with p hp
  exact sub_pos.mpr (lt_of_lt_of_le hp (h.least _))

lemma scaled_eq (J : Line) (G : ℝ → Line) (hi : I < m)
    (hp : I < J (along m z I t)) (hl : lag (J (along m z I t)-I) ≠ 0) :
    scaled m z G I t =
      prefactor J G (I,along m z I t) * ratio (m-I) (J (along m z I t)-I) := by
  simp only [scaled,weight,prefactor,ratio]
  have hd := sub_pos.mpr hi
  have hx := sub_pos.mpr hp
  rw [← mul_assoc,← mul_assoc,← sq,sq_sqrt hd.le]
  field_simp

namespace Profile
variable (h : Profile J G m z A)
include h

lemma scaled_limit (t : ℝ) :
    Tendsto (fun I => scaled m z G I t) (𝓝[<] m)
      (𝓝 (A * (1 + coeff J z * t^2)⁻¹)) := by
  have hq := along_limit m z t
  have he : Tendsto (fun I => (I,along m z I t)) (𝓝[<] m) ((𝓝[<] m) ×ˢ 𝓝 z) :=
    tendsto_id.prodMk hq
  have hx := (spread h.toMinimum).comp he
  have hr : Tendsto (fun I => (J (along m z I t)-I)/(m-I)) (𝓝[<] m)
      (𝓝 (1 + coeff J z * t^2)) := by
    have ha := ((h.quotient_cont.tendsto.comp hq).mul_const (t^2)).const_add 1
    rw [show quotient J z z = coeff J z by simp [quotient]] at ha
    apply ha.congr'
    filter_upwards [self_mem_nhdsWithin] with I hi
    exact (along_identity h.toMinimum hi t).symm
  have hp : 0 < 1 + coeff J z * t^2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.nonneg (sq_nonneg t))
  refine ((h.limit.comp he).mul (ratio_limit (distance_limit m) hx hp hr)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,(lag_limit.comp hx).eventually (eventually_gt_atTop 0)]
    with I hi hl
  exact (scaled_eq J G hi (lt_of_lt_of_le hi (h.least _)) hl.ne').symm

lemma uniform :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ I in 𝓝[<] m, ∀ y, |y-z| < r →
      |prefactor J G (I,y)| ≤ A+1 ∧ 1 ≤ lag (J y-I) := by
  have he : ∀ᶠ p : Pt in (𝓝[<] m) ×ˢ 𝓝 z,
      |prefactor J G p| ≤ A+1 ∧ 1 ≤ lag (J p.2-p.1) := by
    have hl := (lag_limit.comp (spread h.toMinimum)).eventually (eventually_ge_atTop 1)
    have ht : |A| < A+1 := by rw [abs_of_pos h.pos]; linarith
    filter_upwards [h.limit.abs.eventually (gt_mem_nhds ht),hl] with p hu hv
    exact ⟨hu.le,hv⟩
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp he
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r,hr,ha.mono fun I hi y hy => hab hi (hh ?_)⟩
  rwa [Metric.mem_ball,Real.dist_eq]

lemma bound :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ I in 𝓝[<] m, ∀ t, |along m z I t-z| < r →
      |scaled m z G I t| ≤ (A+1)*81 * ((J (along m z I t)-I)/(m-I)) ^ (-(3:ℝ)/4) := by
  obtain ⟨r,hr,hh⟩ := h.uniform
  refine ⟨r,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh] with I hi hb
  intro t ht
  obtain ⟨ha,hl⟩ := hb _ ht
  have hd := sub_pos.mpr (show I < m from hi)
  have hp := h.least (along m z I t)
  have hx := ratio_bound hd (sub_le_sub_right hp I) hl
  rw [scaled_eq J G hi (lt_of_lt_of_le hi hp) (zero_lt_one.trans_le hl).ne',
    abs_mul,abs_of_nonneg hx.1,mul_assoc]
  exact mul_le_mul ha hx.2 hx.1 ((abs_nonneg _).trans ha)

end Profile
end Tangential.PulseEnd
