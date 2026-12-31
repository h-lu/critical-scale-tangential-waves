module
public import Proofs.PhaseLower.Bounds

/-! Uniqueness of the lower correction by the previously proved two-mode frozen classification. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild

variable {g : Geometry} {c : Cells} {F A : ℝ → Field} {P : Line}
  {I t y s C M R : ℝ} {u v V : Field} {x : Pt}
  
def slice (u : Field) (y : ℝ) : Field := liftLine (fun s => u (y,s))

lemma smooth (hu : g.LowerCorrection c u) (y : ℝ) :
    ContDiff ℝ 2 (slice u y) :=
  contDiff_line ((hu.1.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp
    (f:=fun s => (y,s)) (by fun_prop))

lemma laplace (u : Field) (x : Pt) :
    lap (slice u y) x = dy (dy u) (y,x.1) := by rw [slice,lap_line]; rfl

lemma jacobi (hc : c.Lines) (hg : g.Admissible) (hu : g.LowerCorrection c u)
    (hv : g.LowerCorrection c v) (y : ℝ) :
    BoundedJacobi (Frozen.U c (g.κ y) 0 0) (slice u y - slice v y) := by
  have hr : ContDiff ℝ 2 (slice u y - slice v y) := (smooth hu y).sub (smooth hv y)
  have he (x : Pt) : lap (slice u y - slice v y) x =
      2 * g.B₀ c.lower y x.1 * (slice u y - slice v y) x := by
    rw [lap_sub (smooth hu y).contDiffAt (smooth hv y).contDiffAt,laplace,laplace]
    change _ = _ * (u (y,x.1) - v (y,x.1))
    linear_combination hv.2.2 y x.1 - hu.2.2 y x.1
  refine ⟨?_,hr,fun x => ?_⟩
  · obtain ⟨C,hC,hb⟩ := growth hu
    obtain ⟨B,hB,ha⟩ := growth hv
    obtain ⟨R,hR⟩ := confines hc hg y
    apply bounded (V:=fun x => g.B₀ c.lower y x.1) hr he (add_pos hC hB) _
      (fun x => hR x.1)
    intro x
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hb y x.1) (ha y x.1))
  have hh : Frozen.U c (g.κ y) 0 0 x = g.B₀ c.lower y x.1 := by
    simp [Frozen.U,Frozen.profile,Cells.F,Cells.w₀,liftLine,Geometry.B₀]
    ring
  rw [he,hh,neg_add_cancel]

theorem unique (h : ActionData c F P) (hg : g.Admissible) (hu : g.LowerCorrection c u)
    (hv : g.LowerCorrection c v) : u = v := by
  funext z
  rcases z with ⟨y,s⟩
  obtain ⟨a,b,he⟩ := (Frozen.zero h (hg.pos y) 0 _).mp (jacobi h.lines hg hu hv y)
  have hp : 0 < Frozen.K c (g.κ y) 0 := by
    rw [Frozen.K,h.localLaw.value]
    exact mul_pos (third_pos (hg.pos y)) h.lines.kStar_pos
  have h₁ := he (s,0)
  have h₂ := he (s,π / Frozen.K c (g.κ y) 0)
  simp only [slice,liftLine,Pi.sub_apply,mul_zero,cos_zero,sin_zero,mul_one,add_zero,
    mul_div_cancel₀ _ hp.ne',cos_pi,sin_pi,mul_neg_one,mul_neg] at h₁ h₂
  linarith

end Tangential.PhaseLower
