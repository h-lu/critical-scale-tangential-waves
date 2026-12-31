module
public import Proofs.ModeTrack.Hit

/-! The normalized Gaussian test and its tangential derivative in fixed limiting units. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

def mass := √(∫ x, Egauss x ^ 2)

lemma mass_pos : 0 < mass := by
  rw [mass,Rank.E_norm]
  exact sqrt_pos.mpr (mul_pos (by norm_num) Rank.B_pos)

lemma e_pos (s : ℝ) : 0 < eGauss s := div_pos (exp_pos _) mass_pos

lemma smooth : ContDiff ℝ ∞ eGauss := by
  unfold eGauss Egauss
  exact (show ContDiff ℝ ∞ (fun s : ℝ => exp (-3*s^2/5)) by fun_prop).div_const _

lemma regular (hg : g.Admissible) (c : Cells) : SectionBlend.RegularLine (g.b c) := by
  refine SectionCut.periodic_line hg.length (contDiff_const.mul (hg.smooth_pow _)) ?_
  intro y
  simp only [Geometry.b,hg.k_period y]

def test (g : Geometry) (c : Cells) (ξ : Line) (ρ h y : ℝ) : Field :=
  fun p => ξ (√h*(ρ⁻¹*p.1))*eGauss (g.b c (atLine ρ h y p.2)*(ρ⁻¹*p.1))

lemma smooth_test (hg : g.Admissible) (hξ : GaussianCutoff ξ) (c : Cells) (ρ h y : ℝ) :
    ContDiff ℝ ∞ (test g c ξ ρ h y) := by
  unfold test atLine
  exact (hξ.1.comp (by fun_prop)).mul (smooth.comp (((regular hg c).smooth.comp
    (by fun_prop)).mul (by fun_prop)))

lemma outside (hh : 0 < h) (hξ : GaussianCutoff ξ) (hs : s ∉ ReflectLift.band h) :
    ξ (√h*s) = 0 := by
  by_contra hn
  have ht := hξ.2.2.1 (subset_tsupport ξ hn)
  apply hs
  rw [ReflectLift.band,mem_Icc,← abs_le,le_div_iff₀ (sqrt_pos.mpr hh),mul_comm]
  simpa only [abs_mul,abs_of_pos (sqrt_pos.mpr hh)] using (abs_lt.mpr ht).le

lemma cut (hξ : GaussianCutoff ξ) (hh : 0 < h) (g : Geometry) (c : Cells) (ρ y : ℝ) :
    Cut ρ h (test g c ξ ρ h y) := by
  intro p hp
  rw [test,outside hh hξ hp,zero_mul]

lemma tangent (hg : g.Admissible) (c : Cells) (ξ : Line) (ρ h y : ℝ) (p : Pt) :
    dy (test g c ξ ρ h y) p = (-(6/5)*g.b c (atLine ρ h y p.2) *
      deriv (g.b c) (atLine ρ h y p.2) / ρ) * (h*(ρ⁻¹*p.1)^2) * test g c ξ ρ h y p := by
  have ha := ((regular hg c).smooth.differentiable (by simp) _).hasDerivAt.comp
    p.2 (atLine_deriv ρ h y p.2)
  have hb := ((Rank.e_deriv _).comp p.2 (ha.mul_const (ρ⁻¹*p.1))).const_mul (ξ (√h*(ρ⁻¹*p.1)))
  refine hb.deriv.trans ?_
  simp only [test,div_eq_mul_inv,Function.comp_apply]
  ring

end Tangential.ModeGaussian
