module
public import Proofs.Tail.Decay

/-! Mode-by-mode asymptotics at a turning section. The same
integrable majorant works for every higher normal eigenvalue. -/
@[expose] public noncomputable section
namespace Tangential.Tail
open Set Filter MeasureTheory Real
open scoped Topology
variable {c : Cells} {φ : Line} {ν u : ℝ}
variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
variable {G : α → Field} {T : α → ℝ}

def amp (c : Cells) (T : ℝ) := exp (c.μ*(T/2))
lemma amp_pos (c : Cells) (T : ℝ) : 0 < amp c T := exp_pos _

omit [l.IsCountablyGenerated] in
lemma amp_top (hc : c.Lines) (ht : Tendsto T l atTop) :
    Tendsto (fun i => amp c (T i)) l atTop :=
  tendsto_exp_atTop.comp ((ht.atTop_div_const (by norm_num : (0:ℝ) < 2)).const_mul_atTop hc.mu_pos)

variable (hc : c.Lines) (hq : c.PulseStatement)
variable (hG : ∀ᶠ i in l, Wave c.upper (G i) (T i)) (ht : Tendsto T l atTop)
include hc hq hG ht

omit [l.IsCountablyGenerated] in
lemma scaled_source (hm : LineMode c.upper (ν^2) φ) :
    Tendsto (fun i => amp c (T i) * source φ (G i) (T i/2)) l (𝓝 0) := by
  obtain ⟨C,b,_,hb,he⟩ := hc.end_margin hq
  have hh := tendsto_exp_atBot.comp ((ht.atTop_div_const (by norm_num : (0:ℝ) < 2)
    ).const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hb)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hk := hh.const_mul (C^2*(∫ s, |φ s|))
  rw [mul_zero] at hk
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hk
  filter_upwards [hG,ht.eventually he] with i hw hi
  have ha := abs_of_pos (half_pos hw.2.1)
  have hh' := weighted (mode_int hc hm) (a:=c.μ) (z:=T i/2) (r:=c.μ*(T i/2))
    (fun s => hi _ (.inl hw) (s,T i/2) ha.le) (by rw [ha])
  rwa [ha] at hh'

lemma scaled_mode (hm : LineMode c.upper (ν^2) φ) (hn : c.μ ≤ ν)
    (hu : Tendsto (fun i => exp ((c.μ-ν)*(T i/2))) l (𝓝 u)) :
    Tendsto (fun i => amp c (T i) * proj φ (G i) (T i/2)) l
      (𝓝 ((∫ z, u*(exp (ν*z)*source φ c.Q z))/ν)) := by
  let S (i : α) := Ioc (-(T i/2)) (T i/2)
  let f (i : α) := (S i).indicator
    (fun z => exp ((c.μ-ν)*(T i/2))*(exp (ν*z)*source φ (G i) z))
  obtain ⟨C,b,_,hb,he⟩ := hc.end_margin hq
  have hp := hc.mu_pos.trans_le hn
  have hi : Tendsto (fun i => ∫ z, f i z) l
      (𝓝 (∫ z, u*(exp (ν*z)*source φ c.Q z))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((exp_abs_int (sub_pos.mpr hb)).const_mul (C^2*(∫ s, |φ s|))) ?_
    · filter_upwards [hG] with i hw
      have hs := source_cont hc hm hw.1
      exact (Continuous.mul continuous_const (Continuous.mul
        (by fun_prop) hs)).aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [hG,ht.eventually he] with i hw hi
      filter_upwards with z
      unfold f
      by_cases hz : z ∈ S i
      · rw [indicator_of_mem hz,← mul_assoc,← exp_add]
        have hz' : |z| ≤ T i/2 := abs_le.mpr ⟨hz.1.le,hz.2⟩
        refine weighted (mode_int hc hm) (fun s => hi _ (.inl hw) (s,z) hz') ?_
        linarith only [mul_le_mul_of_nonneg_left (le_abs_self z) hp.le,
          mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hn)]
      rw [indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
        (exp_pos _).le
    filter_upwards with z
    refine (hu.mul ((source_limit hc hq hG ht hm z).const_mul (exp (ν*z)))).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (2*|z|))] with i hz
    have hm' : z ∈ S i := ⟨by linarith [neg_le_abs z],by linarith [le_abs_self z]⟩
    simp only [f,indicator_of_mem hm']
  have hd : Tendsto (fun i => ν*(1-exp (-ν*T i))) l (𝓝 ν) := by
    simpa only [sub_zero,mul_one,Function.comp_apply] using
      ((tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos hp))).const_sub 1
        ).const_mul ν
  refine (hi.div hd hp.ne').congr' ?_
  filter_upwards [hG] with i hw
  have hh : 0 < 1-exp (-ν*T i) := sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hw.2.1))
  unfold f S amp
  simp only [Pi.div_apply]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self (half_pos hw.2.1).le),intervalIntegral.integral_const_mul,
    wave_integral hc hm hw,div_eq_iff (mul_pos hp hh).ne']
  rw [show c.μ*(T i/2) = (c.μ-ν)*(T i/2)+ν*(T i/2) by ring,exp_add]
  ring

theorem first_mode :
    Tendsto (fun i => amp c (T i) * proj c.φplus (G i) (T i/2)) l (𝓝 (2*c.CQ)) := by
  have he := scaled_mode hc hq hG ht hc.upper_mode.1 le_rfl (u:=1)
    (by simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l)))
  simp only [one_mul] at he
  convert he using 2
  unfold Cells.CQ source
  have := hc.mu_pos
  field_simp

theorem other_mode (hm : LineMode c.upper (ν^2) φ) (hn : c.μ < ν) :
    Tendsto (fun i => amp c (T i) * proj φ (G i) (T i/2)) l (𝓝 0) := by
  have he := scaled_mode hc hq hG ht hm hn.le
    (tendsto_exp_atBot.comp ((ht.atTop_div_const (by norm_num : (0:ℝ) < 2)
      ).const_mul_atTop_of_neg (sub_neg.mpr hn)))
  simpa only [zero_mul,integral_zero,zero_div] using he

end Tangential.Tail
