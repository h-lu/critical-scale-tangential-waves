module
public import Proofs.CapLimit.Column

/-! The two original symplectic tests survive normalization, translation and passage to the limit. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open PhaseInterior PhaseSection PhaseBracket PhaseFlux
open PhaseDecay hiding wave

lemma stronger {U : ℝ → Data} {L : Set Point} (hu : PhaseLine.Uniform L I₀ 0 U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ∀ s,
      |U h p s| ≤ C * exp (-2*|s|) := by
  obtain ⟨C,hC,hb⟩ := hu.decay.base (-2)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh p hp s
  refine (hh (p.1,p.2.1,s,p.2.2) hp).trans_eq ?_
  change C * (exp (-2*|s|) * h^0) = _
  rw [pow_zero,mul_one]

namespace Limit
variable (H : Limit w s y I α)
include H

lemma pairing (hv : ModeCompact.First (fun j => (w j).v) f) (q : Point) :
    Tendsto (fun j => omega ((w j).col q) (w j).data) atTop
      (𝓝 (omega (lead d (1,y,polar I α) q) (cauchy f))) := by
  obtain ⟨B,hB,hb⟩ := stronger ((position d).next q)
  obtain ⟨C,hC,hc⟩ := stronger ((conjugate d).next q)
  have hD := H.positive
  let M := B*(12+8*D)+C*2
  unfold omega
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun j => ?_)
    ?_ ((exp_abs_int one_pos).const_mul M) (Eventually.of_forall fun r => ?_)
  · obtain ⟨hu,hv⟩ := (w j).col_cont q
    obtain ⟨hx,hy⟩ := (w j).data_cont
    exact ((hu.mul hy).sub (hv.mul hx)).aestronglyMeasurable
  · filter_upwards [H.small.eventually hb,H.small.eventually hc] with j hj hk
    filter_upwards with r
    have h₁ : |((w j).col q).1 r| ≤ B * exp (-2*|r|) := hj _ (w j).center_mem r
    have h₂ : |((w j).col q).2 r| ≤ C * exp (-2*|r|) := hk _ (w j).center_mem r
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have he : |(w j).data.1 r| ≤ 2 * exp |r| :=
      ((w j).first_bd r).trans (le_mul_of_one_le_right zero_le_two
        (one_le_exp_iff.mpr (abs_nonneg r)))
    refine (add_le_add (mul_le_mul h₁ ((w j).second_bd hD r) (abs_nonneg _) (by positivity))
      (mul_le_mul h₂ he (abs_nonneg _) (by positivity))).trans_eq ?_
    have hh : exp (-1*|r|) = exp (-2*|r|)*exp |r| := by rw [← exp_add]; congr 1; ring
    dsimp only [M]
    rw [hh]
    ring
  · obtain ⟨hu,ht⟩ := H.columns q r
    exact (hu.mul (H.second hv r)).sub (ht.mul (hv.value.point (r,0)))

lemma orthogonal (hv : ModeCompact.First (fun j => (w j).v) f) (hq : q ∈ CapProject.axes) :
    omega (lead d (1,y,polar I α) q) (cauchy f) = 0 :=
  tendsto_nhds_unique (H.pairing hv q)
    (tendsto_const_nhds.congr (fun j => ((w j).zero q hq).symm))

end Limit

end Tangential.CapSample
