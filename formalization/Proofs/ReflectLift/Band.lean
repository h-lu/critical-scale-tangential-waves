module
public import Proofs.Reflection.Domain
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-! Compact normal integration for a smooth physical section. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall Deformation

variable {g : Geometry} {h : ℝ} {R f : Field} {s : ℝ} {p : Pt}

abbrev band (h : ℝ) := Icc (-(2/√h)) (2/√h)

lemma band_bound (hh : 0 < h) (hs : s ∈ band h) : |h*s| ≤ 2*√h := by
  rw [abs_mul,abs_of_pos hh]
  have ha := (le_div_iff₀ (Real.sqrt_pos.mpr hh)).mp (abs_le.mpr hs)
  calc
    _ = |s| * √h * √h := by rw [mul_assoc,Real.mul_self_sqrt hh.le,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

variable (b : Setup g h R)
include b

lemma band_in : band h ⊆ normalSet g h :=
  fun _ hs => (band_bound b.pos hs).trans_lt b.input.1

lemma zero_off (hp : p.2 ∉ band h) : R p = 0 := by
  by_contra ha
  exact hp (abs_le.mp (le_of_lt (b.input.2.2.1 (subset_tsupport R ha))))

lemma truncate (u : Field) (y : ℝ) : g.sectionPair h u R y =
    ∫ s in band h, Reflection.inner g h u R (y,s) := by
  have hz : ∀ s ∉ band h, Reflection.inner g h u R (y,s) = 0 := by
    intro s hs
    rw [Reflection.inner,zero_off b (p:=(y,s)) hs,mul_zero,zero_div]
  rw [fiber_eq,setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    fun s hs => hz s (mt (@band_in _ _ _ b s) hs)

lemma regular {n : ℕ∞} (hf : ContDiffOn ℝ n f g.Ω) :
    ContDiff ℝ n (g.projected h R f) := by
  have hw : ContDiffOn ℝ n (g.tubeField h f) (cover g h) :=
    hf.comp ((chart_smooth b.geo h).of_le (by simp)).contDiffOn
      (fun _ hp => zone_subset b.geo (maps b.geo hp))
  have hd : ContDiffOn ℝ n (Reflection.inner g h (g.tubeField h f) R) (cover g h) :=
    (hw.mul (b.input.2.1.of_le (by simp)).contDiffOn).div
      ((factor_smooth b.geo h).of_le (by simp)).contDiffOn fun _ hp => (factor_pos b.geo hp).ne'
  let I := Icc (-(2/√h)) (2/√h)
  let : MeasureSpace I := Measure.Subtype.measureSpace
  have hi : Integrable (fun _ : I => (1:ℝ)) :=
    (integrableOn_iff_comap_subtypeVal (f:=fun _ : ℝ => (1:ℝ))
      (μ:=volume) (s:=I) measurableSet_Icc).mp
      (continuousOn_const.integrableOn_compact isCompact_Icc)
  have hh := TauCeti.contDiffOn_integral_smul_of_contDiffOn hi
    (continuous_subtype_val (p:=fun s : ℝ => s ∈ I))
    cover_open hd (U:=univ) (fun _ _ v => band_in b v.2)
  rw [← contDiffOn_univ]
  apply hh.congr
  intro y _
  simp only [Geometry.projected,truncate b,one_smul]
  exact (integral_subtype measurableSet_Icc
    (fun s => Reflection.inner g h (g.tubeField h f) R (y,s))).symm

end Tangential.ReflectLift
