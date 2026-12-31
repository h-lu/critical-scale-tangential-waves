module
public import Proofs.Band.Family

/-! Translation overlap on the centered window. Uniform estimates
use the normal exponential decay and the tangential tail together. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist Tail Real
open scoped Topology
variable {c : Cells} {W f : Field} {T : ℝ} {v : CField}

def overlap (T : ℝ) (W : Field) (v : CField) :=
  ∫ p in belt (-(T/2)) (T/2), (v p).re*dy W p

lemma core_zero {T : ℝ} (hf : Core T f) : Core 0 f := ⟨shift_zero _,hf.high⟩

lemma sections (ht : 0 < T) (hf : Core 0 f) :
    (∫ p in belt (-(T/2)) (T/2), f p) = ∫ z in -(T/2)..T/2, sectionInt f z := by
  have hi := (belt_integrable f (-(T/2)) (T/2) (-(T/2))).mp (by
    rw [sub_self,show T/2 - -(T/2) = T by ring,IntegrableOn,belt_open]
    exact ((hf.rotate _).decay.on_slab T).integrable)
  have he : belt (-(T/2)) (T/2) = univ ×ˢ Ioc (-(T/2)) (T/2) := by ext; simp [belt]
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold IntegrableOn at hi
  rw [he] at hi ⊢
  change Integrable f ((volume.prod volume).restrict _) at hi
  change (∫ p, f p ∂(volume.prod volume).restrict _) = _
  rw [← Measure.prod_restrict,Measure.restrict_univ] at hi ⊢
  exact integral_prod_symm _ hi

lemma tail_slope (hc : c.Lines) (hq : c.PulseStatement) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ T in atTop, ∀ W, Wave c.upper W T →
      ∀ p ∈ window T, |dy W p| ≤ B*exp (-(1/2)*|p.1|)*exp (-b*|p.2|) := by
  obtain ⟨A,hA,ha⟩ := hc.isUpper.uniform_slope
  obtain ⟨C,b,hC,hb,hh⟩ := hc.end_estimate hq
  refine ⟨√(A*C),b/2,by positivity,by positivity,?_⟩
  filter_upwards [hh] with T h W hw p hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (by positivity),← exp_nat_mul,← exp_nat_mul]
  have hl := (ha _ hw.1 hw.2.2.2.1 p).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h _ (.inl hw) p hp)) (by positivity))
  convert hl using 1
  push_cast
  ring_nf

namespace Family
variable (r : Family c)

def I (n : ℕ) := overlap (r.T n) (r.W n) (r.v n)

lemma tend_mode (p : Pt) : Tendsto (fun n => (r.v n p).re) atTop (𝓝 (dy c.Q p)) := by
  have hh : Tendsto (fun n => dy (r.W n) p) atTop (𝓝 (dy c.Q p)) :=
    r.lines.long_jet r.pulse r.waves r.top 1 p
  have hm := ((Complex.continuous_re.tendsto _).comp (r.close p)).add hh
  simpa only [Function.comp_def,error,defect,Pi.sub_apply,Complex.sub_re,realField,
    Complex.ofReal_re,sub_add_cancel,Complex.zero_re,zero_add] using hm

lemma overlap_limit : Tendsto r.I atTop (𝓝 c.Mz) := by
  obtain ⟨M,hM,hm⟩ := r.bounded
  obtain ⟨B,b,hB,hb,hh⟩ := tail_slope r.lines r.pulse
  let S (n : ℕ) := belt (-(r.T n/2)) (r.T n/2)
  let f (n : ℕ) := (S n).indicator (fun p => (r.v n p).re*dy (r.W n) p)
  have he : r.I = fun n => ∫ p, f n p := by
    ext n
    rw [show f n = _ from rfl,integral_indicator (show MeasurableSet (S n) from belt_meas ..)]
    rfl
  have hi : Integrable (fun p : Pt =>
      (M*B*exp (-(1/2)*|p.1|))*exp (-b*|p.2|)) :=
    ((exp_abs_int (by norm_num : (0:ℝ)<1/2)).const_mul (M*B)).mul_prod (exp_abs_int hb)
  rw [he,Cells.Mz,sqMass,Measure.restrict_univ]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun n =>
      (((cont_re (r.mode n).eq.1).continuous.mul (diff_dy (r.wave n).1.1.1).continuous).aestronglyMeasurable).indicator (belt_meas ..)
  · filter_upwards [hm,r.top.eventually hh] with n hn hg
    filter_upwards with p
    by_cases hp : p ∈ S n
    · have hw : p ∈ window (r.T n) := abs_le.mpr ⟨hp.1.le,hp.2⟩
      unfold f
      rw [indicator_of_mem hp,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul ((Complex.abs_re_le_norm _).trans (hn p hw))
        (hg _ (r.wave n) p hw) (abs_nonneg _) hM.le).trans_eq (by ring)
    unfold f
    rw [indicator_of_notMem hp,norm_zero]
    positivity
  filter_upwards with p
  rw [pow_two]
  refine ((r.tend_mode p).mul (show Tendsto (fun n => dy (r.W n) p) atTop (𝓝 (dy c.Q p)) from
    r.lines.long_jet r.pulse r.waves r.top 1 p)).congr' ?_
  filter_upwards [r.top.eventually (eventually_gt_atTop (2*|p.2|))] with n hn
  unfold f
  rw [indicator_of_mem (show p ∈ S n from
    ⟨by linarith [neg_le_abs p.2],by linarith [le_abs_self p.2]⟩)]

end Family
end Tangential.Band
