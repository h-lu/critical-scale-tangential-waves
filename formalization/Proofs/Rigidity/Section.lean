module
public import Proofs.Data.Unique

/-! A positive normal potential at one end makes a single observation
sufficient. Keep half the normal energy and complete the other square
against the Gaussian. -/
public noncomputable section
namespace Tangential.Data
open MeasureTheory Set
variable {p u d q v : Line} {c : Cells}

lemma SectionEquation.gauss_bound (h : SectionEquation p u d q)
    (hc : c.Lines) (hp : ∀ x, p x ≤ c.V x) :
    lineQ univ p Rank.e ≤ 2 := by
  have hu : lineQ univ p Rank.e ≤ Rank.core c Rank.e := by
    unfold Rank.core lineQ
    rw [Measure.restrict_univ]
    apply integral_mono (Rank.e_weight.dsq.add (weighted_norm h.bound RapidLine.e))
      (Rank.e_weight.dsq.add (Rank.e_weight.pot hc))
    intro x
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp x) (sq_nonneg _))
  linarith only [hu,Rank.e_core hc]

lemma q_minimum (hp : NormalBound (liftLine p)) (hu : RapidLine u) (hd : RapidLine d)
    (hm : ∀ x, 1/2 ≤ p x) : norm2 u / 2 ≤ lineQ univ p (u,d) := by
  rw [separate hp hu hd]
  have hi : (1/2:ℝ)*norm2 u ≤ ∫ x, p x*u x^2 := by
    unfold norm2
    rw [← integral_const_mul]
    exact integral_mono (hu.square.const_mul _) (weighted_norm hp hu)
      (fun x => mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _))
  linarith only [hi,hd.mass]

lemma SectionEquation.forward_bound (h : SectionEquation p u d q)
    (hc : c.Lines) (hp : ∀ x, p x ≤ c.V x)
    (hm : ∀ x, 1/2 ≤ p x) (hv : RapidLine v) :
    (dot v u + dot v eGauss^2/(2*κCone))/2 + dot v eGauss^2/8 ≤
      norm2 v + dot q u + dot v eGauss * dot q eGauss / κCone := by
  let a := -dot v eGauss / κCone
  have h1 := q_minimum h.bound (h.val.remove a) (h.slope.removeD a) hm
  have h2 := (h.val.remove a).mass
  rw [h.q_adjust] at h1
  have h3 := q_minimum h.bound h.val h.slope hm
  have h0 := h.q_adjust 0
  simp only [remove,removeD,zero_smul,sub_zero,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero] at h0
  rw [h0] at h3
  have h4 := mul_le_mul_of_nonneg_left (h.gauss_bound hc hp) (sq_nonneg a)
  have h5 := (hv.sub (h.val.scale (1/2))).mass
  rw [hv.norm_sub h.val] at h5
  unfold a at h1 h2 h4
  unfold κCone at *
  unfold Rank.e at h4
  have h6 := hv.proj_le
  have h7 := h.val.mass
  have h8 := sq_nonneg (dot v eGauss)
  ring_nf at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8]

end Tangential.Data

