module
public import Proofs.GrowingFlux.Drift

/-! Bounds involving the original translation and its derivative instead of dividing by its length. -/
@[expose] public noncomputable section
namespace Tangential.GrowingFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth

variable {V R U F : Field} {η : ℝ} {u : Jet} {z : ℝ}

lemma Translation.signed_deriv (a : Translation V R U) :
    deriv (proj R U) = proj R (dy U) := by
  rw [a.axis.projected_deriv (good_of_rapid a.rapid)]
  have he : proj (dy R) U = 0 := by
    ext t
    have hh (s : ℝ) : U (s,t) = proj R U t * R (s,t) := a.aligned _
    change (∫ s, U (s,t) * dy R (s,t)) = 0
    simp only [hh,mul_assoc,integral_const_mul]
    exact mul_eq_zero_of_right _ (proj_normal a.axis a.frame.unit _)
  rw [he,add_zero]

lemma Translation.proj_slope (a : Translation V R U) (hi : MemLp (fun s => F (s,z)) 2) :
    proj (dy U) F z = deriv (proj R U) z * proj R F z + proj R U z * proj (dy R) F z := by
  have ha := (hi.integrable_mul (a.axis.slice z)).const_mul (deriv (proj R U) z)
  have hb := (hi.integrable_mul (a.axis.y.slice z)).const_mul (proj R U z)
  change _ = deriv (proj R U) z * (∫ s, F (s,z)*R (s,z)) +
    proj R U z * (∫ s, F (s,z)*dy R (s,z))
  erw [← integral_const_mul,← integral_const_mul,← integral_add ha hb]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [a.slope,Pi.mul_apply]
  ring

lemma projection_bound (h : Reduced V R η u) (k : Realizes V R η u F) (z : ℝ) :
    |coordM u R z| ≤ size F z := by
  rw [← k.projected h h.axis]
  simpa only [size_unit h.unit,one_mul] using proj_bound (h.axis.slice z) ((k.sections h).2 z)

lemma signed_bound (a : Translation V R U) (z : ℝ) :
    |proj R U z| ≤ size U z ∧ |deriv (proj R U) z| ≤ size (dy U) z := by
  rw [a.signed_deriv]
  have hu := good_of_rapid a.rapid
  simpa only [size_unit a.frame.unit,one_mul] using
    And.intro (proj_bound (a.axis.slice z) (hu.slice z))
      (proj_bound (a.axis.slice z) (hu.y.slice z))

lemma derivative_product (h : Reduced V R η u) (k : Realizes V R η u F)
    (a : Translation V R U) (z : ℝ) :
    deriv (proj R U*coordM u R) z - bracket R U η u 0 =
      2*(1-η)*(deriv (proj R U) z*coordM u R z) + 2*η*proj (dy U) F z := by
  rw [deriv_mul (a.signed.differentiable (by simp) z) ((h.first h.axis).1 z),
    (h.first h.axis).2,constant h k a 0 z,bracket,momentum,
    a.proj_slope ((k.sections h).2 z),k.projected h h.axis,k.projected h h.axis.y]
  ring

theorem one_sided (h : Reduced V R η u) (k : Realizes V R η u F)
    (a : Translation V R U) (hη : η ∈ Icc (0:ℝ) 1) {ν : ℝ} (hν : 0 < ν)
    (hw : GrowingODE.Controlled F (fun t => ν*t)) : bracket R U η u = 0 := by
  obtain ⟨B,hB,hb⟩ := size_bound a.rapid
  obtain ⟨D,hD,hd⟩ := size_bound a.rapid.y
  have hc : bracket R U η u 0 = 0 := by
    refine no_drift (p:=proj R U * coordM u R) (r:=size F) (a.signed.mul (h.smooth h.axis).1) ((k.sections h).1.sqrt)
      (show 0 < B + 2*D by positivity) ?_ ?_ hν ?_
    · intro z
      rw [Pi.mul_apply,abs_mul,abs_of_nonneg (size_nonneg F z)]
      exact mul_le_mul (((signed_bound a z).1.trans (hb z)).trans
        (le_add_of_nonneg_right (by positivity))) (projection_bound h k z)
          (abs_nonneg _) (by positivity)
    · intro z
      rw [derivative_product h k a,abs_of_nonneg (size_nonneg F z)]
      have h1 := mul_le_mul ((signed_bound a z).2.trans (hd z)) (projection_bound h k z)
        (abs_nonneg _) hD.le
      have h2 := (proj_bound ((good_of_rapid a.rapid.y).slice z) ((k.sections h).2 z)).trans
        (mul_le_mul_of_nonneg_right (hd z) (size_nonneg F z))
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul (deriv _ _),abs_mul (2*η),abs_of_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hη.2)),
        abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη.1)]
      exact (add_le_add (mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hη.2)))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hη.1))).trans (by
          linarith only [mul_nonneg hB.le (size_nonneg F z)])
    obtain ⟨C,hC,hh⟩ := hw
    refine ⟨C,hC,fun t => ?_⟩
    rw [size_window (k.strips h).1]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (hh t) _
  ext z
  exact (constant h k a z 0).trans hc

end Tangential.GrowingFlux

