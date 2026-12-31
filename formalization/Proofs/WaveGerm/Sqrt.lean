module
public import Proofs.WaveGerm.Algebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Polynomial control of the positive square root by differentiating its reciprocal. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


namespace Regime
variable {d : Regime ι} {q p : Bool}


open Real

lemma Jets.sqrt {w : ι → ℝ → ℝ} (hw : d.Jets false w)
    (hs : ∀ᶠ z in d.base, ∀ t, d.scale z ≤ √(w z t)) :
    d.Jets false (fun z t => √(w z t)) := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  let v := fun z t => (√(w z t))⁻¹
  have hpos : ∀ᶠ z in d.base, ∀ t, 0 < w z t :=
    (d.pos.and hs).mono fun _ hz t => Real.sqrt_pos.mp (hz.1.trans_le (hz.2 t))
  have hv : d.Smooth v := by
    filter_upwards [hw.reg,hpos] with z hr hp
    exact (hr.sqrt (fun t => (hp t).ne')).inv (fun t => (Real.sqrt_pos.mpr (hp t)).ne')
  have hb : d.Rate false v := by
    refine Rate.poly_iff.mpr ⟨-1,1,one_pos,?_⟩
    filter_upwards [hs,d.pos] with z hh hz t
    dsimp only [v]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg_one,one_mul]
    exact (inv_le_inv₀ (hz.trans_le (hh t)) hz).mpr (hh t)
  have hj : d.Jets false v := by
    intro n
    induction n with
    | zero => exact Grade.start hv hb
    | succ n ih =>
      apply Grade.step hv hb
      apply (((((d.constant (-1/2:ℝ)) n).pair m (hw.next n)).pair m ih).pair m
        (ih.pair m ih)).congr
      filter_upwards [hw.reg,hpos] with z hr hp t
      have ht := Real.sqrt_pos.mpr (hp t)
      have hd := (Real.hasDerivAt_sqrt (hp t).ne').comp t
        (hr.differentiable (by simp) t).hasDerivAt
      change -1/2 * deriv (w z) t * (√(w z t))⁻¹ * ((√(w z t))⁻¹ * (√(w z t))⁻¹) = _
      exact Eq.trans (by dsimp only [Function.comp_apply]; field_simp)
        (hd.inv ht.ne').deriv.symm
  apply (hw.pair m hj).congr
  filter_upwards [hpos] with z hp t
  change w z t * (√(w z t))⁻¹ = √(w z t)
  rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr (hp t)).ne',← sq,Real.sq_sqrt (hp t).le]

end Regime

end Tangential.WaveGerm
