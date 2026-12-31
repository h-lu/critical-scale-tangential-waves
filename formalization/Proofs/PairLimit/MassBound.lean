module
public import Proofs.PairLimit.Homogeneous

/-! Passing from a marked maximum to the physical mass at every lift of the arclength parameter. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

open Wall ModeSize ModeDecay ModePeak
open _root_.Tangential.Geometry

def price (g : Geometry) (L : ℝ) := (√(volume.real g.Ω)+1) + (L*g.ell+g.r₀)

lemma price_pos (hg : g.Admissible) (hL : 0 < L) : 0 < price g L := by
  have := hg.tubular.1
  have := hg.length
  unfold price
  positivity

lemma periodic (hg : g.Admissible) (c : Cells) (ξ : Line) (h : ℝ) (f : Field) :
    Function.Periodic (g.dataPair c ξ h f) g.ell := by
  have hv : Function.Periodic (g.G c ξ h f) g.ell :=
    ModeGaussian.gaussian_period hg c ξ h (fun y s => Reflection.tube_period hg h y s f)
  intro y
  rw [dataPair,dataPair,hv y,hv.deriv y]

lemma mass (hg : g.Admissible) (hh : 0 < h) (hs : ContDiffOn ℝ ∞ f g.closed)
    (hr : (∃ x ∈ g.Ω, f x ≠ 0) → ∀ m ∈ Icc 0 g.ell,
      h*g.supNorm f < exp ((L*g.ell+g.r₀)/h) * mag (g.dataPair c ξ h f m)) (y : ℝ) :
    l2Norm g.Ω f ≤ exp (price g L/h) * mag (g.dataPair c ξ h f y) := by
  have hp : 0 ≤ mag (g.dataPair c ξ h f y) := sqrt_nonneg _
  by_cases hx : ∃ x ∈ g.Ω, f x ≠ 0
  · obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hg.length y 0
    rw [zero_add] at hi
    have hb := hr hx _ (Ico_subset_Icc_self hi)
    rw [(periodic hg c ξ _ f).sub_zsmul_eq] at hb
    let a := √(volume.real g.Ω)+1
    have ha : 0 < a := by unfold a; positivity
    have hc : a/h ≤ exp (a/h) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine (mass_upper hg hs).trans ?_
    rw [price,add_div,exp_add,mul_assoc]
    calc
      _ = a/h * (h*g.supNorm f) := by rw [← mul_assoc,div_mul_cancel₀ _ hh.ne']
      _ ≤ _ := mul_le_mul hc hb.le (by
        obtain ⟨p,_,he,_⟩ := attained hg hs
        exact mul_nonneg hh.le ((abs_nonneg _).trans_eq he)) (exp_pos _).le
  push Not at hx
  have hz : sqMass g.Ω f = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x h => by simp [hx x h])
  rw [l2Norm,hz,sqrt_zero]
  exact mul_nonneg (exp_pos _).le hp

end Tangential.PairLimit
