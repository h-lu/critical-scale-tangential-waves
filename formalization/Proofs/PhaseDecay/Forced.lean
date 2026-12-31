module
public import Proofs.PhaseDecay.Disk

/-! Pass from a forced graph equation with equivariance to all mixed derivative estimates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j s α : ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

variable [FiniteDimensional ℝ E] {V : E → E} {γ : E → ℝ → E}
  {X Y : E → H c.LStar} {k : E → ℝ} {w : E → D c.LStar}

theorem forced_family (hd : Flow U V γ)
    (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p) (hk' : ∀ p ∈ U, 0 < k p)
    (hx : ∀ p ∈ U, ContinuousAt X p) (hy : ∀ p ∈ U, ContDiffAt ℝ ∞ Y p)
    (hc : ∀ p ∈ U, Core c.LStar (b.B (X p))) (hs : Family U (view b X))
    (hw : Local U (fun p => (w p).val)) (hg : Family U (fun p s => (w p).val (s,0)))
    (ht : ∀ p ∈ U, ∀ t, Y (γ p t) = turn b t (Y p))
    (he : ∀ p ∈ U, op b (k p / c.kStar) (X p) (Y p) = D.embed (w p)) :
    Family U (view b Y) := by
  have hr := fun p hp => div_pos (hk' p hp) b.lines.kStar_pos
  refine hd.linear hk b.lines.isUpper (on_linear b hs.opened hx hy hc hr hw he) hs hg ?_ ?_
  · intro p hp
    rw [orbit_physical b (ht p hp)]
    obtain ⟨d⟩ := frame b.lines (div_pos b.pos (hr p hp))
    have hc' := forced b d (hr p hp) (mul_div_cancel₀ c.LStar (hr p hp).ne') (hc p hp)
      (w p) (he p hp)
    exact smooth_stretch (hc'.smooth.of_le (by simp)) _
  intro p hp s
  rw [orbit_physical b (ht p hp),equation b (hr p hp) (hc p hp) (w p) (he p hp)]
  simp only [stretch_apply,mul_zero]
  rfl

end Tangential.PhaseDecay
