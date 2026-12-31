module
public import Proofs.GrowingCone.Comparison

/-! A uniform sign for the Gaussian cone functional for both periodic backgrounds and pulses. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

def Admits (w : Field) (ν : ℝ) :=
  0 ≤ ν ∧ (2*ν < 1/20 ∨ ν < 3/2 ∧ SmallEnds w)

structure Solution (c : Cells) (w : Field) (ν : ℝ) (D : Field) : Prop where
  base : Background c w w
  rate : Admits w ν
  field : c.DifferenceField w w ν D
  axial : Data.Even D

variable {c : Cells} {w D : Field} {ν : ℝ}

namespace Solution

variable (h : Solution c w ν D)
include h

lemma reg (n : ℕ) : Reg ν n D :=
  h.field.higher h.base.lines h.base.left h.base.right h.rate.1 n

lemma reverse : Solution c (rev w) ν (rev D) := by
  refine ⟨⟨h.base.lines,h.base.ranks,rev_norm h.base.left,rev_norm h.base.right⟩,
    ⟨h.rate.1,?_⟩,rev_diff h.field,fun _ _ => h.axial _ _⟩
  exact h.rate.2.imp id fun ht => ⟨ht.1,ht.2.rev⟩

lemma tail (z : ℝ) (hb : ∀ x, w (x,z) ≤ 1/500) :
    3 * Phi D z ≤ Phi' D z := by
  have hq := h.base.equation h.field h.rate.1 z
  rw [show row (meanPotential c w w) z = fun x => c.V x-2*row w z x by
    ext x; simp only [row,meanPotential,Pi.sub_apply,liftLine]; ring] at hq
  have hv : RapidLine (row (dy D) z) :=
    (Control.of_higher (n:=0) (h.reg 1).2.2).slice _
  have hp (s : ℝ) : 0 ≤ row w z s := (h.base.left.2.2 _).1
  have hg : Rank.Nice (row w z) :=
    ⟨h.base.left.2.1.continuous.comp (continuous_id.prodMk continuous_const),
      1/500,fun s => (abs_of_nonneg (hp _)).trans_le (hb s)⟩
  have he : 0 * (norm2 (remove (row D z) (alpha (row D z) (row (dy D) z))) +
      alpha (row D z) (row (dy D) z)^2) ≤ Phi' D z - 2*(3/2)*Phi D z :=
    cone_bound (small_test h.base.lines hg hp hb) hq (fun s => h.axial s z) hv
  linarith only [he]

lemma estimate (z : ℝ) :
    ∃ γ ∈ Icc (1/20:ℝ) (3/2), 2*γ*Phi D z ≤ Phi' D z := by
  obtain ⟨ε,hε,γ,hγ,he⟩ := h.base.bound h.field h.rate.1 h.axial z
  have hu := (h.base.equation h.field h.rate.1 z).val
  exact ⟨γ,hγ,sub_nonneg.mp ((mul_nonneg hε.le
    (add_nonneg (hu.remove _).mass (sq_nonneg _))).trans he)⟩

theorem sign (z : ℝ) : Phi D z ≤ 0 := by
  rcases h.rate.2 with ht|⟨ht,B,hB⟩
  · exact (h.base.scalar h.field h.rate.1 ht h.axial).nonpos z
  refine compare (B:=B) (Phi_deriv (h.reg 2)) (fun t hh => ?_) (Phi_growth (h.reg 2))
    (by linarith only [ht]) (fun t hh => h.tail t (hB t (hh.trans (le_abs_self _)))) z
  obtain ⟨γ,hγ,he⟩ := h.estimate t
  have : 0 < γ := lt_of_lt_of_le (by norm_num) hγ.1
  exact lt_of_lt_of_le (by positivity) he

end Solution

end Tangential.GrowingCone

