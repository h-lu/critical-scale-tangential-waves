module
public import Proofs.Rigidity.Forward

/-! Injectivity on ends with a positive potential. This applies both to
differences of solutions and to linearized fields. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set Data
variable {D w u : Field} {c : Cells} {z ν : ℝ}

lemma Cells.DifferenceField.enlarge (h : c.DifferenceField w u 0 D) (hn : 0 ≤ ν) :
    c.DifferenceField w u ν D := by
  obtain ⟨C,hC,hg⟩ := h.2.2
  exact ⟨h.1,h.2.1,C,hC,fun x => (hg x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (abs_nonneg _))) hC.le)⟩

namespace Data
lemma rev_forward (h : ContDiff ℝ 2 D) (hz : observe D z = 0) :
    Phi (rev D) (-z) = -forward D z := by
  have he : dot (row (dy (rev D)) (-z)) (row (rev D) (-z)) =
      -dot (row (dy D) z) (row D z) := by
    simp only [dot,row,rev_dy h,rev,neg_neg,neg_mul,integral_neg]
  have ht := rev_observe h z
  rw [data_eq,Prod.mk.injEq] at ht
  rw [Phi,phi,alpha,he]
  change _ - 2*κCone*((observe (dy (rev D)) (-z)+κCone*observe (rev D) (-z))/(2*κCone))^2 = _
  rw [ht.1,ht.2,hz,forward,κCone]
  ring

namespace Background
variable (h : Background c w u) (hD : c.DifferenceField w u 0 D)
include h hD

lemma even : Even D := by
  obtain ⟨ν,hn,_,hν⟩ := small_rate h.lines
  exact hν w u D h.left h.right (hD.enlarge hn.le)

lemma forward_estimate (hm : ∀ s, 1/2 ≤ meanPotential c w u (s,z)) :
    Data.forward D z / 2 + observe (dy D) z ^ 2 / 8 ≤ speed D z := by
  have hv : Control 0 (dy D) := Control.of_higher (n := 0)
    (hD.higher h.lines h.left h.right le_rfl 1).2.2
  apply (h.equation hD le_rfl z).forward_bound h.lines _ hm (hv.slice z)
  intro x
  exact (sub_le_self _ (h.right.nonneg (x,z))).trans (sub_le_self _ (h.left.nonneg (x,z)))

theorem one (hm : ∀ t, z ≤ t → ∀ s, 1/2 ≤ meanPotential c w u (s,t))
    (hz : observe D z = 0) : D = 0 := by
  have hr : Background c (rev w) (rev u) := ⟨h.lines,h.ranks,rev_norm h.left,rev_norm h.right⟩
  have he := (hr.scalar (rev_diff hD) le_rfl (by norm_num) (hr.even (rev_diff hD))).nonpos (-z)
  rw [rev_forward hD.1 hz,neg_nonpos] at he
  have hg := hD.higher h.lines h.left h.right le_rfl 2
  have h1 (t : ℝ) (ht : z ≤ t) := h.forward_estimate hD (hm t ht)
  have h2 := forward_zero (forward_deriv hg) (forward_bdd hg)
    (fun t ht => (le_add_of_nonneg_right (show 0 ≤ observe (dy D) t ^ 2 / 8 by positivity)).trans (h1 t ht)) he
  have hp : observe (dy D) z = 0 := by nlinarith only [h2,h1 z le_rfl,he]
  apply h.rigidity hD le_rfl (by norm_num) (h.even hD) (z := z)
  rw [data_eq,hz,hp]; rfl

end Background
end Data
end Tangential

