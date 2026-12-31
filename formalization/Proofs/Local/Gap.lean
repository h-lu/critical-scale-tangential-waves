module
public import Proofs.Branch.Flux

/-! A three-dimensional low spectral subspace. A positive direction
whose squared residual is smaller than the gap times its energy
can be removed from the count, including at equality. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory
variable {t : Option ℝ} {U f : Field} {δ : ℝ} {u v w : Jet}

def ThreeGap (t : Option ℝ) (U : Field) (δ : ℝ) :=
  ∃ e : Fin 3 → Field, (∀ i, L2Cell t (e i)) ∧
    ∀ v, CellForm t v → (∀ i, pair t v.1 (e i) = 0) → δ * cellMass t v ≤ cellQ t U v

structure SoftDirection (t : Option ℝ) (U : Field) (δ : ℝ) (u : Jet) : Prop where
  form : CellForm t u
  pos : 0 < cellQ t U u
  residual : ∃ f : Field, L2Cell t f ∧ pair t f f < δ * cellQ t U u ∧
    ∀ v, CellForm t v → energy t U u v = pair t v.1 f

lemma pair_sq_bound (hf : L2Cell t f) (hv : CellForm t v) :
    pair t v.1 f ^ 2 ≤ cellMass t v * pair t f f := by
  have hh : |pair t v.1 f| ≤ massNorm t v.1 * massNorm t f := integral_cs hv.l2 hf
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,massNorm_sq,massNorm_sq,pair_self t v.1] at h
  exact h

lemma CellForm.eq_zero_of_mass (hv : CellForm t v) (hc : Continuous v.1)
    (hm : cellMass t v = 0) : v.1 = 0 := by
  apply hv.pair.1.val.eq_zero hc
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v.1 x)) hv.int_mass).mp hm
  filter_upwards [he] with x hx
  exact sq_eq_zero_iff.mp hx

lemma cellQ_smul (t : Option ℝ) (U : Field) (v : Jet) (a : ℝ) :
    cellQ t U (a • v) = a^2 * cellQ t U v := by
  rw [← energy_self,energy_smul,energy_comm,energy_smul,energy_self,sq,mul_assoc]

lemma SoftDirection.eliminate (h : SoftDirection t U δ u) (hu : Matched U)
    (hv : CellForm t v) (hn : cellQ t U v ≤ 0) (a : ℝ)
    (hg : δ * cellMass t (a • u + v) ≤ cellQ t U (a • u + v)) :
    a = 0 ∧ cellQ t U v = 0 ∧ cellMass t v = 0 := by
  let w := a • u + v
  have hw : CellForm t w := (h.form.smul a).add hv
  obtain ⟨f,hf,hsmall,he⟩ := h.residual
  have hq : cellQ t U w = 2*a * energy t U u w - a^2 * cellQ t U u + cellQ t U v := by
    unfold w
    rw [cellQ_linear hu h.form hv,energy_comm t U u (a • u + v),
      energy_add hu (h.form.smul a) hv h.form,energy_smul,energy_self,energy_comm t U v]
    ring
  have hcs := pair_sq_bound hf hw
  rw [← he w hw] at hcs
  change δ * cellMass t w ≤ cellQ t U w at hg
  have hpos := h.pos
  have hz : cellMass t w = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (CellForm.mass_nonneg _ _) (Ne.symm hne)
    have hs := hcs.trans_lt (mul_lt_mul_of_pos_left hsmall hp)
    have h1 := mul_le_mul_of_nonneg_right (hg.trans_eq hq) hpos.le
    nlinarith only [hs,h1,mul_nonpos_of_nonpos_of_nonneg hn hpos.le,
      sq_nonneg (energy t U u w-a*cellQ t U u)]
  rw [hz,zero_mul] at hcs
  rw [hz,mul_zero] at hg
  have he0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  rw [he0,mul_zero,zero_sub] at hq
  have ha : a = 0 := by
    by_contra hne
    linarith only [hg,hq,hn,mul_pos (sq_pos_of_ne_zero hne) hpos]
  simp only [w,ha,zero_smul,zero_add] at hz hg
  exact ⟨ha,le_antisymm hn hg,hz⟩

end Tangential
