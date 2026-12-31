module
public import Proofs.CylLow.System

/-! Control on the span of a finite set of eigenmodes, including repeated eigenvalues. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


variable {ι : Type} [Fintype ι] {j : ι → ℕ} {z : ι → ℝ}

def span (w : S.Resolution) (j : ι → ℕ) (z : ι → ℝ) := ∑ i, z i • w.source (j i)
def acted (w : S.Resolution) (j : ι → ℕ) (z : ι → ℝ) := fun i => z i * w.l (j i)

namespace Span
variable (w : S.Resolution)

lemma val (j : ι → ℕ) (z : ι → ℝ) :
    (S.frame.B (span w j z):Field) = ∑ i, z i • w.vec (j i) := by
  funext p
  change BoundedContinuousFunction.evalCLM ℝ p (S.frame.B (∑ i, z i • w.source (j i))) = _
  rw [map_sum,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul]; rfl

lemma smooth (j : ι → ℕ) (z : ι → ℝ) : Smooth T (S.frame.B (span w j z)) := by
  refine ⟨?_,S.frame.period _⟩
  rw [val]
  rw [show (∑ i, z i • w.vec (j i)) = fun p => ∑ i, z i • w.vec (j i) p by
    funext p; rw [Finset.sum_apply]; rfl]
  exact ContDiff.sum fun i _ => (w.smooth (j i)).reg.const_smul (z i)

lemma square (hj : Function.Injective j) (z : ι → ℝ) :
    ‖S.embed (span w j z)‖^2 = ∑ i, z i^2 := by
  rw [← w.square hj,← S.J_mass (w.domain_sum ..),← S.J_embed,val]
  simp only [System.Resolution.combine,fst_jet_sum,Prod.smul_fst,jet]

lemma op (j : ι → ℕ) (z : ι → ℝ) :
    S.op (span w j z) =
      S.W (S.embed (span w j (acted w j z)) + S.offset • S.embed (span w j z)) := by
  simp only [span,acted,map_sum,map_smul,map_add,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show S.op (w.source (j i)) = _ from w.eq _]
  module

lemma shift_bound (hj : Function.Injective j) (hl : ∀ i, |w.l (j i)| ≤ e)
    (he : 0 ≤ e) (z : ι → ℝ) :
    ‖S.embed (span w j (acted w j z))‖ ≤ e*‖S.embed (span w j z)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [square w hj,mul_pow,square w hj,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [acted,mul_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hl i).trans (le_abs_self e))) (sq_nonneg _)

lemma op_bound (ctl : Control S a L C) (hL : 0 < L)
    (hj : Function.Injective j) (hl : ∀ i, |w.l (j i)| ≤ e) (he : e ∈ Icc (0:ℝ) 1) (z : ι → ℝ) :
    ‖S.op (span w j z)‖ ≤ 2*(1+L)*‖S.embed (span w j z)‖ := by
  rw [op]
  refine (ctl.W_bound _).trans ((mul_le_mul_of_nonneg_left (norm_add_le ..) two_pos.le).trans ?_)
  rw [norm_smul,ctl.shift,Real.norm_eq_abs,abs_of_pos hL]
  linarith only [shift_bound w hj hl he.1 z,
    mul_le_mul_of_nonneg_right he.2 (norm_nonneg (S.embed (span w j z)))]

lemma norm_bound (ctl : Control S a L C) (hL : 0 < L) (hc : 0 < C)
    (hj : Function.Injective j) (hl : ∀ i, |w.l (j i)| ≤ e) (he : e ∈ Icc (0:ℝ) 1) (z : ι → ℝ) :
    ‖span w j z‖ ≤ C*(2*(1+L))*‖S.embed (span w j z)‖ := by
  rw [mul_assoc C]
  exact (ctl.coercive _).trans (mul_le_mul_of_nonneg_left (op_bound w ctl hL hj hl he z) hc.le)


lemma form (hj : Function.Injective j) (hl : ∀ i, |w.l (j i)| ≤ e)
    (he : e ≤ 1) (z : ι → ℝ) :
    CylForm.form T M V (jet (S.frame.B (span w j z))) ≤ ‖S.embed (span w j z)‖^2 := by
  have hf := (S.strong (smooth w j z)).form
  have hv := S.self hf
  have hs := S.weak hf (S.strong (smooth w j z))
    ((Lp.memLp _).ae_eq (S.image (smooth w j z)))
  rw [jet,← pair_of_ae (S.frame.R_ae (span w j z)) (S.image (smooth w j z)),op,← S.W_symm,
    inner_add_right,real_inner_smul_right] at hs
  rw [← S.J_mass hf,jet,S.J_embed] at hv
  have hp := (le_abs_self _).trans
    (abs_real_inner_le_norm (S.embed (span w j z)) (S.embed (span w j (acted w j z))))
  have ha : ‖S.embed (span w j (acted w j z))‖ ≤ 1*‖S.embed (span w j z)‖ :=
    shift_bound w hj (fun i => (hl i).trans he) zero_le_one z
  have hb := hp.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  change _ = ⟪S.embed (span w j z),S.embed (span w j (acted w j z))⟫ +
    S.offset*⟪S.embed (span w j z),S.embed (span w j z)⟫ at hs
  rw [real_inner_self_eq_norm_sq] at hs
  rw [jet]
  linarith only [hs,hv,hb]

end Span

end Tangential.CylLow
