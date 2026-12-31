module
public import Proofs.GrowthRate.Distance
public import TauCeti.Analysis.Calculus.PeriodicDeriv

/-! A sufficiently long period makes the partition cost smaller than the uniform gap and flattens the slope on each crest. -/
@[expose] public noncomputable section
namespace Tangential.GrowthRate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap

variable {c : Cells} {θ : Line} {ν l b B d : ℝ}

lemma Profile.wide (h : Profile ν l θ) (r B : ℝ) (hd : 0 < d) :
    ∀ᶠ T in atTop, ∀ a : ℝ,
      (∀ z, deriv (stretch θ (r/T) (a/T)) z ^ 2 ≤ d/2) ∧
      (∀ z, sin (stretch θ (r/T) (a/T) z) ≠ 0 → Far B T (r*z+a)) := by
  obtain ⟨C,hC,hb⟩ := periodic_bound (h.smooth.continuous_deriv (by simp)) h.periodic.deriv
  obtain ⟨u,hu,hh⟩ := h.vanishes
  have h0 : Tendsto (fun T => (C*|r/T|)^2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=r)).div_atTop tendsto_id).abs.const_mul C).pow 2
  have h1 : Tendsto (fun T => B/T) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=B)).div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),h0.eventually (ge_mem_nhds (half_pos hd)),
    h1.eventually (ge_mem_nhds hu)] with T hT ht hv a
  constructor
  · intro z
    rw [stretch_der h.smooth,← sq_abs,abs_mul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)) 2).trans ht
  intro z hz k
  by_contra! hn
  have hm : |r/T*z+a/T-k*1| ≤ u := by
    rw [show r/T*z+a/T-k*1 = (r*z+a-k*T)/T by field_simp,abs_div,abs_of_pos hT]
    exact (div_le_div_of_nonneg_right hn.le hT.le).trans hv
  have he := hh _ hm
  rw [h.periodic.sub_int_mul_eq] at he
  exact hz (by rw [stretch,he,sin_zero])

theorem wide (hc : c.Planar) (hu : UpperRate c ν) (hd : 0 < d) :
    ∀ᶠ T in atTop, ∀ X A, WaveEnd c T X → UnitFrame X A → ∀ a,
      Coercive c (shift X a) (rescaled c (shift A a)) d →
      Allows c (shift X a) (rescaled c (shift A a)) ν := by
  have hn := (first_pos hc.1).trans hu.1
  obtain ⟨b,hs,hb⟩ := hu.2.2
  obtain ⟨l,hl,hL⟩ := exists_between (lt_sqrt_of_sq_lt hb)
  have hp := hn.trans hl
  have he : l^2 < b := by nlinarith [sq_sqrt hs.1.le]
  let m := min d ((b-l^2)/2)
  have hm : 0 < m := lt_min hd (half_pos (sub_pos.mpr he))
  obtain ⟨B,hB,hf⟩ := GrowthGap.region hc hs (show m+l^2 < b by
    unfold m; linarith [min_le_right d ((b-l^2)/2)])
  obtain ⟨θ,hθ⟩ := profile hp hl
  filter_upwards [hf,hθ.wide c.unitScale B hm,eventually_gt_atTop (0:ℝ)]
    with T ht hw hT X A hx ha a h
  let q := stretch θ (c.unitScale/T) (a/T)
  have hq : ContDiff ℝ ∞ q := stretch_smooth hθ.smooth _ _
  obtain ⟨p,hp'⟩ := hθ.weight hn (div_pos hc.1.unitScale_pos hT) (a/T)
  exact ⟨m/2,half_pos hm,speed l q,p,continuous_const.mul hq.sin.continuous,hp',
    combine hc.1 ((hx.cell hc.2.2.2.1).shift _) (decrease h (min_le_left ..)) hq
      (hw a).1 (fun z hz => ht _ _ hx ha a z ((hw a).2 z hz))⟩

end Tangential.GrowthRate

