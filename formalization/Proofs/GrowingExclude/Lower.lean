module
public import Proofs.GrowingExclude.Periodic

/-! A lower exponential bound at the negative end is incompatible with strictly faster decay of the moving window. -/
@[expose] public noncomputable section
namespace Tangential.GrowingExclude
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingWeak GrowingODE GrowthWeight GrowthGap GrowthRate
open GrowingAxis

variable {c : Cells} {F : Field} {a ν : ℝ}

lemma conflict (hf : Transverse.Regular F) (hc : Controlled F (fun t => ν*t))
    (ha : 0 < a) (hν : a < ν) {B : ℝ} (hB : 0 < B)
    (hl : ∀ᶠ t in atBot, B*exp (a*t) ≤ size F t) : False := by
  obtain ⟨C,hC,hb⟩ := hc
  have he : Tendsto (fun t => 2*C*exp ((ν-a)*t)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (f:=id) (sub_pos.mpr hν)).mpr tendsto_id)).const_mul (2*C)
  obtain ⟨r,hr⟩ := eventually_atBot.mp hl
  obtain ⟨t,ht,ht'⟩ := ((he.eventually (gt_mem_nhds hB)).and (eventually_le_atBot (r-1))).exists
  have hi : cost (size F) t ≤ (C*exp (ν*t))^2 := by
    rw [size_window hf.val]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (hb t) 2
  obtain ⟨z,hz,hk⟩ := find_small (size_cont hf) (by positivity) hi
    (x:=t) (y:=t+1/2) (by linarith) (by linarith) (by ring)
  have hle : B*exp (a*t) ≤ 2*C*exp (ν*t) := by
    rw [mul_assoc 2]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz.1 ha.le)) hB.le).trans
      ((hr z (by linarith [hz.2])).trans ((le_abs_self _).trans hk))
  rw [← le_div_iff₀ (exp_pos _),mul_div_assoc,← exp_sub,← sub_mul] at hle
  exact ht.not_ge hle

lemma ground_lower (hc : c.Lines) {W : Field} (hw : PositiveCell c.upper W)
    (he : EvenZ W) (t : ℝ) : P c W 0 * exp (-c.μ*|t|) ≤ P c W t := by
  have hl := projection_growth hc hw he t (-t)
  rw [neg_add_cancel,abs_neg,mul_comm] at hl
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact hl

lemma pulse_lower (hc : c.Planar) (x : ℝ) :
    ∃ B > 0, ∀ᶠ z in atBot,
       B*exp (first c*z) ≤ size (dy c.Q) (c.unitScale*z+x) := by
  have hw := (GrowthGap.pulse hc).1
  have he := hc.2.2.2.1.2.2.1
  have hd := ((hc.2.2.2.1.1 _).mp (GrowthGap.pulse hc)).2
  obtain ⟨A,hA⟩ := far_length hc.1 hw hd he
  have hm := hc.1.mu_pos
  have hp : 0 < P c c.Q 0 := Tail.proj_pos hc.1 hw _
  have hr := hc.1.unitScale_pos
  refine ⟨c.μ/2 * P c c.Q 0 * exp (c.μ*x),by positivity,?_⟩
  filter_upwards [eventually_le_atBot ((min (-A) 0-x)/c.unitScale)] with z hz
  have ht : c.unitScale*z+x ≤ min (-A) 0 := by
    rw [le_div_iff₀ hr] at hz
    linarith
  have h0 := ht.trans (min_le_right ..)
  have h1 : A ≤ |c.unitScale*z+x| := by
    rw [abs_of_nonpos h0]; linarith [ht.trans (min_le_left ..)]
  refine le_trans ?_ (hA _ h1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ground_lower hc.1 hw he _) (by positivity))
  rw [mul_assoc (c.μ/2 * _),← exp_add,abs_of_nonpos h0,← mul_assoc]
  have he' : first c = c.μ*c.unitScale := by rw [first,Cells.unitScale,div_eq_mul_inv]
  rw [he',show c.μ*x+c.μ*c.unitScale*z = -c.μ* -(c.unitScale*z+x) by ring]

end Tangential.GrowingExclude

