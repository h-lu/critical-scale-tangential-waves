module
public import Proofs.Crest.Point
public import Proofs.NeumannGap.Gap
public import Proofs.Weak.Multiplier

/-! The shifted Neumann potential and the curvature constraint at the crest. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open NeumannGap

lemma bd {f : Line} (h : NormalDecay (liftLine f)) : ∃ C, ∀ s, |f s| ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded
  exact ⟨C,fun s => hC (s,0) trivial⟩

lemma l2 {f : Line} (h : NormalDecay (liftLine f)) : MemLp f 2 :=
  (memLp_two_iff_integrable_sq (h.1.comp (continuous_id'.prodMk (continuous_const (y:=(0:ℝ))))
    ).aestronglyMeasurable).mpr (h.sq.slice 0)

def potential (c : Cells) (f : Line) : Line := fun s => c.V s - 2*f s

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma shifted : ∃ A d, Shift (potential c f) A d := by
  obtain ⟨B,hB⟩ := bd h.fd
  let A : LineForm.Weight := ⟨fun s => √(c.V s - 2*f s + 2*B),
    ((h.lines.V_even.smooth.continuous.sub (continuous_const.mul h.fc.smooth.continuous)
      ).add continuous_const).sqrt⟩
  have hp (s) : f s ≤ B := (le_abs_self _).trans (hB s)
  have ha (s) : A s^2 = c.V s - 2*f s + 2*B :=
    Real.sq_sqrt (by linarith [h.lines.V_min s,hp s])
  refine ⟨A,2*B+1,?_,?_,?_,?_⟩
  · intro s; simp [potential,h.lines.V_even.even,h.fc.even]
  · intro s; rw [ha,potential]; ring
  · intro s
    have hh : |s| / 2 ≤ √(3*s^2/4) := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [div_pow,sq_abs]
      nlinarith [sq_nonneg s]
    rw [mul_pow,ha]
    linarith only [hh.trans (h.lines.V_linear s),hp s,h.lines.V_min s]
  exact fun _ hu => hu.core h.lines ⟨h.fc.smooth.continuous,B,hB⟩

lemma regularK : Regular k := by
  refine ⟨h.kc.smooth.of_le (by simp),h.kc.even,⟨l2 h.kd,?_,?_⟩⟩
  · have hg : MemLp (fun s : ℝ => |s| * k s) 2 := l2 (h.kd.mul_left NormalBound.abs_fst)
    apply (hg.const_mul (rate k 0)).mono' (h.kc.smooth.continuous_deriv (by simp)).aestronglyMeasurable
    refine Eventually.of_forall fun s => ?_
    change ‖deriv k s‖ ≤ rate k 0 * (|s| * k s)
    rw [Real.norm_eq_abs,(h.k_D s).deriv,abs_mul,abs_mul,abs_neg,abs_of_pos (h.b_pos s),
      abs_of_pos (h.kp s)]
    exact (show |s| * rate k s * k s = rate k s * (|s| * k s) by ring).trans_le
      (mul_le_mul_of_nonneg_right (h.b_bound s) (mul_nonneg (abs_nonneg _) (h.kp s).le))
  exact (h.kd.sq.mul_left NormalBound.abs_fst).slice 0

lemma second_decay : NormalDecay (liftLine (deriv (deriv f))) := by
  rw [h.equation]
  exact ((h.fd.mul_left h.Vbound).sub (h.fd.prod h.fd)).add h.kd

end Law
end Tangential.Crest
