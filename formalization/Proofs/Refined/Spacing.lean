module
public import Proofs.Refined.Floor

/-! The refined two-step spacing for any sequence having stress limits. -/
@[expose] public noncomputable section
namespace Tangential.Refined
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap GrowthRate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {σ τ H ξ T : Line} {σₙ : ℕ → Line}
  {B ε K L a d t y h : ℝ} {Y S : Steps} {U : Solutions}

open ModePeak ForcedPeak
variable (hc : c.Planar) (hg : g.Admissible) (hl : g.StressLimits c A S U H)

lemma logarithm {D C : ℝ} (hh : 0 < h) (he : exp (-C/h) ≤ D) :
    0 < D ∧ -C ≤ h*log D := by
  refine ⟨(exp_pos _).trans_le he,?_⟩
  have hl := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at hl
  rw [mul_comm]
  exact (div_le_iff₀ hh).mp hl

include hc hg hl in
lemma gaps (hu : g.Upper c A) (hB : 0 < B) (hs : g.SequenceBound A B S U)
    (I : ℕ → ℕ) (ht : Tendsto (fun n => g.eigenvalue (S n) (U n) (I n+1)) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let l := g.eigenvalue (S n) (U n)
      let gap := l (I n+1+2) - l (I n+1)
      0 < gap ∧ g.spacingFloor c H - ε ≤ S n * log gap := by
  obtain ⟨ξ,hξ⟩ := cutoff
  obtain ⟨σ,hσ,hcost⟩ := distance hc hg hl _ (half_pos hε)
  obtain ⟨T,L,hw,m,hm,hreach⟩ := weights hc hg hl hσ
  let a := ε/8/g.r₀
  have hr := hg.tubular.1
  have ha : 0 < a := by unfold a; positivity
  have he : a*g.r₀ = ε/8 := div_mul_cancel₀ _ hr.ne'
  have hd : 0 < ε/4 := by positivity
  have hp := ThreeModes.along hc hg hu hB hs hξ hw ha hd (positive hc hg hl hσ)
    (Eventually.of_forall (fun _ => ⟨m,hm,hreach⟩)) ht
  filter_upwards [hp,hs.2] with n hn hu'
  have hb := logarithm hu'.1.1 hn
  refine ⟨hb.1,le_trans ?_ hb.2⟩
  rw [ThreeModes.price,mul_assoc,he]
  linarith only [hcost]

include hc hg in
theorem spacing (hu : g.Upper c A) : g.RefinedSpacing c A := by
  intro B hB S U hs H hl i hi ht ε hε
  let I := fun n => i n-1
  have he (n : ℕ) : I n+1 = i n := Nat.sub_add_cancel (hi n)
  have ht' : Tendsto (fun n => g.eigenvalue (S n) (U n) (I n+1)) atTop (𝓝 0) := by
    simpa only [he] using ht
  simpa only [he] using gaps hc hg hl hu hB hs I ht' hε

end Tangential.Refined
