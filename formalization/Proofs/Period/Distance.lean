module
public import Proofs.Period.Second

/-! The gap prevents the exact solution from reaching the boundary
of a tube around an approximate one. The mass is the unnormalized
integral over one full physical period. -/
@[expose] public noncomputable section
namespace Tangential.PeriodLaw
open Galerkin Set
variable {c : Cells} {V : Line} {T d : ℝ} {U W : Field}

structure Trial (V : Line) (T d : ℝ) (U : Field) : Prop where
  length : 2 ≤ T
  positive : 0 < d
  small : d ≤ 1
  domain : Domain V T U
  size : Uniform univ U (11/2)
  residual : N T (defect V U) ≤ d^2/64
  gap : Gap V T U d

lemma domain_of_wave (hc : c.Lines) (hw : Wave c.upper W T) : Domain c.upper T W := by
  have h := hw.1.core hc.isUpper hw.2.2.1
  exact ⟨hw.1.1.1,h.period,h.l2,(h.operator hc.isUpper).l2,
    Moving.even hw.1 hc.isUpper,hw.2.2.2.1⟩

lemma lin_diff (hw : PositiveCell V W) (hu : ContDiff ℝ 2 U) :
    linearized V U (W-U) = (W-U)*(W-U) - defect V U := by
  rw [linearized,defect,A_sub V hw.1.1 hu,hw.A_eq,two_smul]
  ring

namespace Trial
variable (h : Trial c.upper T d U)
include h

lemma bounded : BoundedField U := ⟨_,h.size⟩
lemma pos : 0 < T := lt_of_lt_of_le (by norm_num) h.length

lemma error (hc : c.Lines) (hw : Wave c.upper W T) (he : Uniform univ (W-U) (d/4)) :
    N T (W-U) ≤ d/48 ∧ N T (A c.upper (W-U)) ≤ 12*(d/48) := by
  have hf := (domain_of_wave hc hw).sub h.domain
  have hs := massNorm_mul hf.mass hf.smooth.continuous (a:=d/4) fun p => he p trivial
  have hr := h.domain.defect_mass h.bounded
  have hl : N T (linearized c.upper U (W-U)) ≤ d/4*N T (W-U)+d^2/64 := by
    rw [lin_diff hw.1 h.domain.smooth]
    exact (massNorm_sub hs.1 hr).trans (add_le_add hs.2 h.residual)
  have hN : N T (W-U) ≤ d/48 := by
    apply le_of_mul_le_mul_left _ h.positive
    linarith only [h.gap _ hf,hl]
  have hL : N T (linearized c.upper U (W-U)) ≤ d/48 := by
    have hd := h.positive
    nlinarith only [hl,mul_le_mul_of_nonneg_left hN hd.le,
      mul_le_mul_of_nonneg_right h.small hd.le]
  have hu := massNorm_mul hf.mass h.domain.smooth.continuous (a:=11/2)
    fun p => h.size p trivial
  have ha : A c.upper (W-U) = linearized c.upper U (W-U) + (2:ℝ) • (U*(W-U)) :=
    (sub_add_cancel ..).symm
  refine ⟨hN,?_⟩
  rw [ha]
  apply (massNorm_add (hf.linear h.domain.smooth.continuous h.bounded)
    (hu.1.const_smul (2:ℝ))).trans
  rw [massNorm_smul _ hu.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hL,hu.2,hN]

theorem improve (hc : c.Lines) (hw : Wave c.upper W T)
    (he : Uniform univ (W-U) (d/4)) : Uniform univ (W-U) (d/6) := by
  obtain ⟨h1,h2⟩ := h.error hc hw he
  have ht := h.pos
  have h3 : 2*T⁻¹+4 ≤ 5 := by
    rw [← div_eq_mul_inv]
    linarith only [(div_le_iff₀ ht).mpr (show 2 ≤ 1*T by simpa using h.length)]
  have hd := h.positive
  intro p _
  apply le_of_sq_le_sq _ (by positivity)
  refine (((domain_of_wave hc hw).sub h.domain).uniform hc ht p).trans ?_
  have h4 := massNorm_nonneg (some T) (W-U)
  refine (mul_le_mul (mul_le_mul h3 h1 h4 (by norm_num)) h2 (massNorm_nonneg ..)
    (by positivity)).trans ?_
  linarith only [sq_nonneg d]

end Trial
end Tangential.PeriodLaw
