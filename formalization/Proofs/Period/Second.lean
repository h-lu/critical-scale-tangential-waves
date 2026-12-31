module
public import Proofs.Period.Gap

/-! Use the trial itself to supply the negative direction. -/
public noncomputable section
namespace Tangential.PeriodLaw
open Galerkin
variable {c : Cells} {V : Line} {T d : ℝ} {U : Field}

lemma Domain.defect_mass (h : Domain V T U) (hb : BoundedField U) :
    L2Cell (some T) (defect V U) :=
  h.image.sub (massNorm_mul h.mass h.smooth.continuous hb.le_sup).1

lemma Domain.negative (h : Domain c.upper T U) (hc : c.Lines) (ht : 0 < T)
    (hb : BoundedField U) (hr : 2 * N T (defect c.upper U) ≤ (1-d)*N T U) :
    pair (some T) U (linearized c.upper U U) ≤ -d * N T U ^ 2 := by
  have he : linearized c.upper U U = (2:ℝ) • defect c.upper U - A c.upper U := by
    rw [linearized,defect,two_smul,two_smul]
    abel
  have hm := h.defect_mass hb
  have hh := (le_abs_self _).trans (pair_abs_le hm h.mass)
  rw [he,pair_comm,pair_sub (hm.const_smul _) h.image h.mass,pair_smul,pair_comm _ (A c.upper U)]
  linarith only [hh,h.energy hc ht,mul_le_mul_of_nonneg_right hr (massNorm_nonneg (some T) U)]

lemma Second.absolute (hs : Second c.upper T U d) (hc : c.Lines)
    (ht : 0 < T) (hd : 0 < d) (h : Domain c.upper T U) (hb : BoundedField U)
    (hp : 0 < N T U) (hn : pair (some T) U (linearized c.upper U U) ≤ -d * N T U ^ 2) :
    Gap c.upper T U d := by
  obtain ⟨l,hl⟩ := hs
  have h0 : l U ≠ 0 := by
    intro he
    linarith only [hl _ h he,hn,mul_pos hd (sq_pos_of_pos hp)]
  intro f hf
  let a := -(l f)/l U
  have ha : l (f+a • U) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,show a * l U = -l f from div_mul_cancel₀ _ h0,add_neg_cancel]
  have hw := h.smul a
  have hu := h.smooth.continuous
  have hg := hl _ (hf.add hw) ha
  rw [linearized_add c.upper U hf.smooth hw.smooth] at hg
  refine gap_vector hd hf.mass hw.mass (hf.linear hu hb) (hw.linear hu hb)
    (hf.adjoint hw hc ht hu hb) ?_ hg
  unfold N
  rw [linearized_smul,pair_smul,pair_smul_right,massNorm_smul a h.mass,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg a)]

lemma Second.gap (hs : Second c.upper T U d) (hc : c.Lines) (ht : 0 < T)
    (hd : 0 < d) (h : Domain c.upper T U) (hb : BoundedField U)
    (hp : 0 < N T U) (hr : 2 * N T (defect c.upper U) ≤ (1-d)*N T U) :
    Gap c.upper T U d :=
  hs.absolute hc ht hd h hb hp (h.negative hc ht hb hr)

end Tangential.PeriodLaw
