module
public import Proofs.Direction.Normalize
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-! Smooth divided differences in the tangential coordinate, including the central fibre. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def average (r : ℝ) (k : ℕ) (g : Field) : Field := fun p =>
  ∫ t in (0 : ℝ)..1, t^k * g (p.1,r + t*(p.2-r))

variable {g : Field} (r : ℝ) (k : ℕ)

lemma average_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (average r k g) := by
  let G := fun p : Pt × ℝ => p.2 ^ k * g (p.1.1,r + p.2*(p.1.2-r))
  have hd : ContDiff ℝ ∞ G := by
    unfold G
    apply ContDiff.mul
    · fun_prop
    apply hg.comp
    fun_prop
  let I := Icc (0:ℝ) 1
  have hi : Integrable (fun _ : I => (1:ℝ)) := integrable_const _
  have h := TauCeti.contDiffOn_integral_smul_of_contDiffOn hi
    (continuous_subtype_val (p := fun t : ℝ => t ∈ I)) isOpen_univ
    (n := ⊤) hd.contDiffOn (U := univ) (fun _ _ _ => mem_univ _)
  rw [← contDiffOn_univ]
  apply h.congr
  intro p _
  simp only [average,one_smul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype measurableSet_Icc (fun t => G (p,t))).symm

lemma deriv_average_aux {G : Field} (hd : ContDiff ℝ ∞ G) (z : ℝ) :
    deriv (fun u => ∫ t in (0:ℝ)..1, G (u,t)) z = ∫ t in (0:ℝ)..1, dx G (z,t) := by
  have h := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hd.of_le (m := 1) (by simp)).contDiffOn (x₀ := z) (a := 0) (b := 1) (subset_univ _)
  simp only [dx_eq (hd.differentiable (by simp) _)]
  exact h.2.deriv

lemma dx_average (hg : ContDiff ℝ ∞ g) : dx (average r k g) = average r k (dx g) := by
  funext p
  let G := fun u : Pt => u.2 ^ k * g (u.1,r + u.2*(p.2-r))
  have d : ContDiff ℝ ∞ G := by
    unfold G
    apply ContDiff.mul
    · fun_prop
    apply hg.comp
    fun_prop
  change deriv (fun u => ∫ t in (0:ℝ)..1, G (u,t)) p.1 = _
  rw [deriv_average_aux d]
  apply intervalIntegral.integral_congr
  intro t _
  exact ((slice_x (hg.differentiable (by simp)) (p.1,r + t*(p.2-r))).const_mul (t^k)).deriv

lemma dy_average (hg : ContDiff ℝ ∞ g) : dy (average r k g) = average r (k+1) (dy g) := by
  funext p
  let G := fun u : Pt => u.2 ^ k * g (p.1,r + u.2*(u.1-r))
  have d : ContDiff ℝ ∞ G := by
    unfold G
    apply ContDiff.mul
    · fun_prop
    apply hg.comp
    fun_prop
  change deriv (fun z => ∫ t in (0:ℝ)..1, G (z,t)) p.2 = _
  rw [deriv_average_aux d]
  apply intervalIntegral.integral_congr
  intro t _
  have h : HasDerivAt (fun z => r + t*(z-r)) t p.2 := by
    simpa using (((hasDerivAt_id' p.2).sub_const r).const_mul t).const_add r
  have hh := ((slice_y (hg.differentiable (by simp)) (p.1,r + t*(p.2-r))).comp p.2 h).const_mul (t^k)
  exact hh.deriv.trans (by dsimp; ring)

end Tangential.Deformation

