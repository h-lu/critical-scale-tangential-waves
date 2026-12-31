module
public import Proofs.TrialBound.Initial

/-! Transfer of uniform difference bounds to the actual derivative at every point of the closed segment. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart
variable {t C : ℝ} {f : Field}

lemma nonisolated (ht : t ∈ seg) : (𝓝[seg \ {t}] t).NeBot :=
  accPt_principal_iff_clusterPt.mp ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/5) t ht).accPt)

lemma speed {g : Line} (ht : t ∈ seg) (hc : 0 ≤ C)
    (h : ∀ u ∈ seg, |g u - g t| ≤ C * |u-t|) : |deriv g t| ≤ C := by
  by_cases hd : DifferentiableAt ℝ g t
  · have := nonisolated ht
    apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp
      (hd.hasDerivAt.hasDerivWithinAt (s:=seg))).abs
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu.2))).mpr (h u hu.1)
  rw [deriv_zero_of_not_differentiableAt hd,abs_zero]
  exact hc

abbrev μstrip := volume.restrict Trials.strip

lemma N_eq (h : MemLp f 2 μstrip) :
    Trials.N f = (eLpNorm f 2 μstrip).toReal / √π := by
  rw [Trials.N,Real.sqrt_div (show 0 ≤ sqMass Trials.strip f from integral_nonneg fun _ => sq_nonneg _),
    ← Wall.sq_eq h.coeFn_toLp,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp]

lemma N_smul (h : MemLp f 2 μstrip) (c : ℝ) : Trials.N (c • f) = |c| * Trials.N f := by
  rw [N_eq (h.const_smul c),N_eq h,← Lp.norm_toLp _ (h.const_smul c),
    ← Lp.norm_toLp _ h,MemLp.toLp_const_smul,norm_smul,Real.norm_eq_abs,mul_div_assoc]

theorem speed_L2 {F : ℝ → Field} (ht : t ∈ seg) (hc : 0 ≤ C)
    (hm : ∀ u, MemLp (F u) 2 μstrip)
    (hd : ∀ p, DifferentiableAt ℝ (fun u => F u p) t)
    (h : ∀ u ∈ seg, Trials.N (F u - F t) ≤ C * |u-t|) :
    MemLp (Trials.trialPrime F t) 2 μstrip ∧ Trials.N (Trials.trialPrime F t) ≤ C := by
  let G := fun u : ℝ => (u-t)⁻¹ • (F u - F t)
  have hg (u : ℝ) : MemLp (G u) 2 μstrip := ((hm u).sub (hm t)).const_smul _
  let l := 𝓝[seg \ {t}] t
  have : l.NeBot := nonisolated ht
  have he : ∀ᵐ p ∂μstrip, Tendsto (fun u => G u p) l (𝓝 (Trials.trialPrime F t p)) := by
    refine Eventually.of_forall fun p => ?_
    have ha := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hd p).hasDerivAt.hasDerivWithinAt (s:=seg))
    rw [show (fun u => G u p) = slope (fun u => F u p) t from funext fun u => (slope_def_module (fun v => F v p) t u).symm]
    exact ha
  have hi := aestronglyMeasurable_of_tendsto_ae l (fun u => (hg u).aestronglyMeasurable) he
  have hb : ∀ᶠ u in l, eLpNorm (G u) 2 μstrip ≤ ENNReal.ofReal (C*√π) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← ENNReal.toReal_le_toReal (hg u).eLpNorm_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity),← div_le_iff₀ (by positivity : 0 < √π),
      ← N_eq (hg u)]
    unfold G
    rw [N_smul ((hm u).sub (hm t)),abs_inv,← div_eq_inv_mul]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu.2))).mpr (h u hu.1)
  have hle := Lp.eLpNorm_le_of_ae_tendsto hb (fun u => (hg u).aestronglyMeasurable) hi he
  have hh : MemLp (Trials.trialPrime F t) 2 μstrip := hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hh,?_⟩
  rw [N_eq hh,div_le_iff₀ (by positivity : 0 < √π)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Tangential.Certificate.TrialBound
