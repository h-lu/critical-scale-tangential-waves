module
public import Proofs.CylLow.Select
public import Proofs.ModePeak.Penalize

/-! A bounded normal coordinate for a nonvanishing section of the selected mode. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


lemma upper_contact (ctl : Control S a L C) (hl : 0 < L) (w : Candidate S D e f u)
    (he : D*e*√T ≤ 1) {p z : Pt} (hp : ModePeak.Contact f p z 2) :
    1 + a*|z.1| ≤ 25+4*L := by
  have hm := (ctl.met z).2
  have hk := S.pos z
  have hi : (M⁻¹) z ≤ 2 := (le_abs_self _).trans (inv_bound ctl.small z)
  have hki : 0 < (M⁻¹) z := inv_pos.mpr hk
  have h₁ := (le_abs_self _).trans ((w.force z).trans he)
  have h₂ : dx M z * dx f z ≤ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (ctl.small.2.2.2.1 z) hp.first (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h₃ : dy M⁻¹ z * dy f z ≤ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (ctl.small.2.2.2.2 z) hp.second (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h₄ : M z * dx (dx f) z ≤ 8 := by
    linarith only [mul_le_mul_of_nonneg_left hp.normal hk.le,hm]
  have h₅ : (M⁻¹) z * dy (dy f) z ≤ 8 := by
    linarith only [mul_le_mul_of_nonneg_left hp.tangent hki.le,hi]
  have h₆ : L*(M z*f z) ≤ 4*L := by
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (w.sup z)) hk.le
    exact (mul_le_mul_of_nonneg_left (show M z*f z ≤ 4 by linarith only [hh,hm]) hl.le).trans_eq
      (mul_comm _ _)
  have h₇ := (ctl.conf z).trans (le_mul_of_one_le_right
    (zero_le_one.trans (S.positive z)) hp.large)
  have HH := congrFun w.source.eq z
  rw [System.L,dx_mul S.smooth.diff w.smooth.first.diff,
    dy_mul S.smooth_inv.diff w.smooth.second.diff,ctl.shift] at HH
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at HH
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,HH]

def Peak (T R : ℝ) (f : Field) :=
  ∃ s ∈ Icc (-R) R, ∃ t ∈ Icc 0 T, 1 ≤ f (s,t)

lemma peak (ctl : Control S a L C) (ha : 0 < a) (hl : 0 < L) (w : Candidate S D e f u)
    (he : D*e*√T ≤ 1) (hp : ∃ p, f p = 1) :
    Peak T ((25+4*L)/a) f := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨z,hz⟩ := ModePeak.contact w.smooth.reg hp two_pos
    (fun y _ => (le_abs_self _).trans (w.sup y))
  obtain ⟨t,ht,hv⟩ := representative w.smooth.per S.frame.pos z
  refine ⟨z.1,abs_le.mp ((le_div_iff₀' ha).mpr ?_),t,ht,hz.large.trans_eq hv⟩
  linarith only [upper_contact ctl hl w he hz]

end Tangential.CylLow
