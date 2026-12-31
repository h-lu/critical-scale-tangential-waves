module
public import Proofs.GrowingCone.Sign

/-! Vanishing Gaussian Cauchy data force an even admissible solution to vanish on both half-planes. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

variable {c : Cells} {w D : Field} {ν z t : ℝ}

namespace Solution
variable (h : Solution c w ν D)
include h

lemma vanishing (hz : Phi D z = 0) (ht : z ≤ t) (s : ℝ) : D (s,t) = 0 := by
  have hb (y : ℝ) : 3*Phi D y ≤ Phi' D y := by
    obtain ⟨γ,hγ,hg⟩ := h.estimate y
    linarith only [hg,mul_le_mul_of_nonpos_right hγ.2 (h.sign y)]
  obtain ⟨h1,h2⟩ := propagate (Phi_deriv (h.reg 2)) h.sign hb hz ht
  obtain ⟨ε,hε,γ,_,hg⟩ := h.base.bound h.field h.rate.1 h.axial t
  rw [h1,h2,mul_zero,sub_zero] at hg
  have hu := (h.base.equation h.field h.rate.1 t).val
  let a := alpha (row D t) (row (dy D) t)
  have hl : norm2 (remove (row D t) a)+a^2 ≤ 0 := nonpos_of_mul_nonpos_right hg hε
  have hp := (hu.remove a).mass
  have ha : a = 0 := by nlinarith only [hp,hl]
  have hh := (hu.remove a).norm_zero (by linarith only [hp,hl,sq_nonneg a])
  rw [ha,remove,zero_smul,sub_zero] at hh
  exact congrFun hh s

theorem unique (hz : sectionData D z = 0) : D = 0 := by
  have hr := rev_Phi h.field.1 hz
  have hh : Phi D z = 0 := by linarith only [hr,h.sign z,h.reverse.sign (-z)]
  have hh' : Phi (rev D) (-z) = 0 := by rw [hr,hh,neg_zero]
  ext ⟨s,t⟩
  rcases le_total z t with hy|hy
  · exact h.vanishing hh hy s
  simpa only [rev,neg_neg,Pi.zero_apply] using h.reverse.vanishing hh' (neg_le_neg hy) s

end Solution

end Tangential.GrowingCone

