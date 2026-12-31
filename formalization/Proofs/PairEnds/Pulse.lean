module
public import Proofs.PairEnds.Periodic

/-! The first-mode lower bound and the cost of a nonzero pulse translation. -/
@[expose] public noncomputable section
namespace Tangential.PairEnds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeWeight

variable {c : Cells} {W V f : Field} {σ : Line} {a ν C k x y t : ℝ}

lemma fades (h : Decays W) (s : ℝ) : Tendsto (fun z => W (s,z)) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := h ε hε
  filter_upwards [eventually_le_atBot (-R)] with z hz
  rw [Real.dist_eq,sub_zero]
  exact hR _ ((neg_le_abs z |>.trans (snd_le_mag (s,z))) |>.trans'
    (by linarith))

lemma exponential (hν : 0 < ν) (C : ℝ) :
    Tendsto (fun t => C*exp (ν*t)) atBot (𝓝 0) := by
  simpa only [Function.comp_def,id_eq,mul_zero] using (Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_pos (f:=id) hν).mpr tendsto_id)).const_mul C

lemma cannot (hc : c.Planar) (hν : c.μ < ν) (h : ∀ p : Pt, c.Q p ≤ C*exp (ν*p.2)) :
    False := by
  have hw := (GrowthGap.pulse hc).1
  have hp : 0 < P c c.Q 0 := Tail.proj_pos hc.1 hw _
  have hm := hc.1.upper_mode
  have hi := (hw.normal_decay hc.1.isUpper).prod (hm.1.decay hc.1.isUpper.confines)
  have hl := exponential (sub_pos.mpr hν) (C * ∫ s, c.φplus s)
  obtain ⟨t,ht,ht'⟩ := ((hl.eventually (gt_mem_nhds hp)).and (eventually_le_atBot 0)).exists
  apply ht.not_ge
  have hh : P c c.Q t ≤ C*exp (ν*t)*(∫ s, c.φplus s) := by
    rw [← integral_const_mul]
    exact integral_mono (hi.slice t) ((Tail.mode_int hc.1 hm.1).const_mul _)
      (fun s => mul_le_mul_of_nonneg_right (h (s,t)) (hm.2.2 s).le)
  have h₁ := (GrowingExclude.ground_lower hc.1 hw hc.2.2.2.1.2.2.1 t).trans hh
  rw [abs_of_nonpos ht',neg_mul_neg,← le_div_iff₀ (exp_pos _)] at h₁
  convert h₁ using 1
  rw [sub_mul,exp_sub]
  ring

lemma iterate {q : Line} (ha : 0 < a) (hν : 0 < ν) (hq : Tendsto q atBot (𝓝 0))
    (h : ∀ t, q t - q (t-a) ≤ C*exp (ν*t)) (t : ℝ) :
    q t ≤ (C/(1-exp (ν*(-a))))*exp (ν*t) := by
  let D := C/(1-exp (ν*(-a)))
  let r : Line := fun u => q u - D*exp (ν*u)
  have hD : D*(1-exp (ν*(-a))) = C :=
    div_mul_cancel₀ _ (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).ne'
  have hr (u : ℝ) : r u ≤ r (u-a) := by
    simp only [r,show ν*(u-a) = ν*u+ν*(-a) by ring,exp_add]
    linarith only [h u,congrArg (fun z => z*exp (ν*u)) hD]
  have hn (n : ℕ) : r t ≤ r (t-n*a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact ih.trans (hr _)
  have hz : Tendsto r atBot (𝓝 0) := by
    simpa only [sub_zero] using hq.sub (exponential hν D)
  exact sub_nonpos.mp (ge_of_tendsto (hz.comp (back ha t)) (Eventually.of_forall hn))

end Tangential.PairEnds
