module
public import Proofs.PhaseBuild.Integral

/-! Uniform persistence of the positive speed and negative twist after summation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

namespace Built
variable (d : Built g c A I₀)

lemma close (m : ℕ) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z => d.K t z - g.Kpath c z) q‖ ≤ a := by
  obtain ⟨C,hC,hb⟩ := d.path_error m
  filter_upwards [Wall.small_iff.mp hb,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (div_pos ha hC))] with t ht hh q hq
  exact (ht q hq).trans ((le_div_iff₀' hC).mp hh)

lemma margins : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ q ∈ kRange I₀, d.K t q ∈ Icc a C ∧ freqDer (d.K t) q ∈ Icc (-C) (-a) := by
  obtain ⟨a,C,ha,hC,hb⟩ := leading_control d.act d.geo d.range.2 d.range.1.le
  refine ⟨a/2,C+a,half_pos ha,by positivity,?_⟩
  filter_upwards [d.close 0 (half_pos ha),d.close 1 (half_pos ha),self_mem_nhdsWithin]
    with t h₀ h₁ ht q hq
  have hv := h₀ q hq
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hv
  have hw := h₁ q hq
  have hd : DifferentiableAt ℝ (d.K t) q := (d.speed.smooth 0 ht hq).differentiableAt (by simp)
  have hk := (speed_regular d.act d.geo d.range.2 hq).differentiableAt (by simp)
  rw [norm_iteratedFDeriv_one,fderiv_fun_sub hd hk] at hw
  have hh : |freqDer (d.K t) q - freqDer (g.Kpath c) q| ≤ a/2 := by
    rw [freqDer_apply hd,freqDer_apply hk,← Real.norm_eq_abs,← sub_apply]
    exact ((fderiv ℝ (d.K t) q - fderiv ℝ (g.Kpath c) q).le_of_opNorm_le hw _).trans
      (by simp [Prod.norm_def])
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hb q hq
  obtain ⟨h₅,h₆⟩ := abs_le.mp hv
  obtain ⟨h₇,h₈⟩ := abs_le.mp hh
  simp only [mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem frequency : d.approx.FrequencyControl g c I₀ := by
  obtain ⟨a,C,ha,hC,hb⟩ := d.margins
  refine ⟨d.endpoint_error,a,C,ha,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t hh ht ρ hr I hj
  have hq (y : ℝ) : (ρ,y,I) ∈ kRange I₀ := ⟨hr,hj⟩
  refine ⟨?_,fun y => hh _ (hq y)⟩
  exact integral_bounds (K:=d.K t) (ρ:=ρ) (I:=I) d.geo
    (fun y => d.speed.smooth 0 ht (hq y)) (fun y => (hh _ (hq y)).2)

end Built

end Tangential.PhaseBuild
