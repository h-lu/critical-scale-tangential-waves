module
public import Proofs.IndexStrip.Flat

/-! A single finite bound for the number of low directions on all shorter strips, including arbitrarily short remainders. -/
@[expose] public noncomputable section
namespace Tangential.IndexStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U : Field} {i j : ℕ} {C B T M K l ε : ℝ}

lemma frequency (j : ℤ) (hl : 0 < l) (hm : l ≤ M) :
    (Angle.freq (2*M) j)^2 ≤ (Angle.freq (2*l) j)^2 := by
  rw [Angle.freq,Angle.freq,div_pow,div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)

lemma crude (hc : c.Lines) (hm : 0 < M) (K : ℝ) :
    ∃ n, ∀ l : ℝ, 0 < l → l ≤ M → Rank l (liftLine c.upper) K n := by
  obtain ⟨b⟩ := Galerkin.frame hc (show 0 < 2*M by positivity)
  let S := {i | b.level i ≤ K}
  let := (b.finite K).fintype
  refine ⟨Fintype.card ↥S,fun l hl h => ?_⟩
  let w : Galerkin.Frame c (2*l) :=
    ⟨hc,by positivity,b.l,b.e,b.levels,b.escapes,b.lowest,b.ground,b.mode,b.unit,b.total⟩
  refine rank hl hc.1 (fun i : ↥S => w.vec i.val) (fun i => w.basis.l2 _) ?_
  intro u hu ho
  apply w.basis.minmax hc.1.lift w.strong hu
  intro i hi
  have hj : b.level i ≤ w.level i := add_le_add_right (frequency i.2 hl h) _
  exact ho ⟨i,hj.trans hi.le⟩

lemma wave (hc : c.Planar) (hT : Wave c.upper W T) : ∃ δ > 0, Rank T (c.U W) δ 2 :=
  PowerRank.one_period hc hT

end Tangential.IndexStrip
