module
public import Proofs.GrowingPoint.Value
public import Proofs.Data.Even

/-! From finite-window growth to a classical difference field in normalized coordinates. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest
open GrowingSmooth

variable {c : Cells} {W F R : Field} {ν : ℝ} {u : Jet}

lemma uniform {f : Field} (hf : SmoothRapid f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC,h⟩ := ((hf 0).2 1 one_pos).mono (show (-1 : ℝ) ≤ 0 by norm_num)
  exact ⟨C,hC,fun x => by simpa using h () x⟩

lemma potential_eq (c : Cells) (W : Field) :
    potential c W = meanPotential c (c.normalized W) (c.normalized W) := by
  ext x
  simp only [potential,meanPotential,liftLine,Pi.sub_apply]
  ring

lemma bounds (hc : c.Lines) (hw : PositiveCell c.upper W) :
    ∃ B : ℝ, 0 < B ∧ (∀ x, -B ≤ potential c W x) ∧ (∀ x, |dy (potential c W) x| ≤ B) := by
  have h : SmoothRapid (c.normalized W) := (hc.normalized hw).higher hc
  obtain ⟨A,hA,ha⟩ := uniform h
  obtain ⟨D,hD,hd⟩ := uniform h.y
  have hv := ((hc.V_growth 0).1 ()).differentiable (by simp)
  have hf := h.smooth.differentiable (by simp)
  refine ⟨2*A+2*D,by positivity,fun x => ?_,fun x => ?_⟩
  · unfold potential
    linarith only [hD,(le_abs_self _).trans (ha x),(sqrt_nonneg _).trans (hc.V_linear x.1)]
  rw [potential_eq,meanPotential,dy_sub (hv.sub hf) hf,dy_sub hv hf,dy_line,
    Pi.sub_apply,Pi.sub_apply,Pi.zero_apply]
  exact abs_le.mpr (by constructor <;> linarith only [hA,(abs_le.mp (hd x)).1,(abs_le.mp (hd x)).2])

theorem difference (hc : c.Lines) (hw : PositiveCell c.upper W)
    (h : Reduced (potential c W) R 1 u) (k : Realizes (potential c W) R 1 u F)
    (hg : Controlled u.1 (fun t => ν*|t|)) :
    c.DifferenceField (c.normalized W) (c.normalized W) ν F := by
  have he : lap F = potential c W * F := by simpa [source,driver] using k.eq
  refine ⟨c2 k.smooth,fun x => ?_,?_⟩
  · rw [he,Pi.mul_apply,potential]; ring
  obtain ⟨B,hB,hv,hd⟩ := bounds hc hw
  refine pointwise k.smooth he (((h.potential 0).1 ()).differentiable (by simp))
    hB hv hd (k.strips h).1 ?_
  obtain ⟨C,hC,hg⟩ := hg
  exact ⟨C,hC,fun t => by rw [← GrowingLine.local_congr k.val]; exact hg t⟩

end Tangential.GrowingPoint

