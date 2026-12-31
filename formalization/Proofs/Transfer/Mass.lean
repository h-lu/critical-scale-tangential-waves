module
public import Proofs.Transfer.Equation

/-! Fatou on centered fundamental regions gives finite plane mass.
No assumption is made about where other peaks of the sequence lie. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter Galerkin
open scoped Topology ENNReal
variable {c : Cells} {T : ℕ → ℝ} {F : ℕ → Field} {f : Field} {M : ℝ}

structure Expanding (V : Line) (T : ℕ → ℝ) (F : ℕ → Field) (f : Field) (M : ℝ) : Prop where
  long : Tendsto T atTop atTop
  test : ∀ n, Variational V (T n) (F n)
  limit : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))
  cell : PositiveCell V f
  value : Tendsto (fun n => cubic (T n) (F n)) atTop (𝓝 M)

namespace Expanding
variable (h : Expanding c.upper T F f M) (hc : c.Lines)
include h hc

lemma bound : MemLp f 2 ∧ (∫ x, f x^2) ≤ M := by
  let S := fun n => belt (-(T n/2)) (-(T n/2)+T n)
  let u := fun n => (S n).indicator (fun x => F n x ^ 2)
  have hs (n) : MeasurableSet (S n) := belt_meas _ _
  have hp (n x) : 0 ≤ u n x := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hi (n) : Integrable (u n) ∧ (∫ x, u n x) ≤ cubic (T n) (F n) := by
    have ha := (h.test n).allowed
    have he : Period (fun x => F n x^2) (T n) := by simp only [sq]; exact ha.2.mul ha.2
    obtain ⟨hj,hk⟩ := he.from_slab ha.1 ((h.test n).norms hc).1.integrable_sq (-(T n/2))
    rw [show u n = (S n).indicator (fun x => F n x ^ 2) from rfl,
      integral_indicator (hs n)]
    exact ⟨hj.integrable_indicator (hs n),hk.le.trans ((h.test n).mass_le hc)⟩
  have hl (x : Pt) : Tendsto (fun n => u n x) atTop (𝓝 (f x^2)) := by
    refine ((h.limit x).pow 2).congr' ?_
    filter_upwards [h.long.eventually (eventually_gt_atTop (2*|x.2|))] with n hn
    exact (indicator_of_mem (show x ∈ S n from ⟨by linarith [neg_le_abs x.2],
      by linarith [le_abs_self x.2]⟩) (fun x => F n x ^ 2)).symm
  have hb : (∫⁻ x, ‖f x ^ 2‖ₑ) ≤ ENNReal.ofReal M := by
    have hu := lintegral_liminf_le' (μ := volume) (u := atTop) (fun n => (hi n).1.aemeasurable.eNorm)
    refine le_trans (le_of_eq (lintegral_congr fun x => (hl x).eNorm.liminf_eq.symm)) (hu.trans ?_)
    rw [← (ENNReal.tendsto_ofReal h.value).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n).1]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [Real.norm_of_nonneg (hp n _)]
    exact (hi n).2
  have hI : Integrable (fun x => f x^2) :=
    ⟨(h.cell.1.1.continuous.pow 2).aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hI] at hb
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hm := ge_of_tendsto h.value (Eventually.of_forall fun n => (h.test n).pos.le)
  exact ⟨(memLp_two_iff_integrable_sq h.cell.1.1.continuous.aestronglyMeasurable).mpr hI,
    (ENNReal.ofReal_le_ofReal_iff hm).mp hb⟩

lemma positive : 0 < M := by
  obtain ⟨hi,he⟩ := h.bound hc
  refine lt_of_lt_of_le ?_ he
  exact integral_pos_of_integrable_nonneg_ne_zero (h.cell.1.1.continuous.pow 2)
    hi.integrable_sq (fun x => sq_nonneg _) (x := 0) (pow_ne_zero _ (h.cell.2.2 _).ne')

lemma pulse : Pulse c.upper f :=
  h.cell.pulse hc.isUpper (decays_of_l2 (h.cell.uniformContinuous hc.isUpper) (h.bound hc).1)

lemma rotate (a : ℝ) : Expanding c.upper T (fun n => shift (F n) a) (shift f a) M := by
  refine ⟨h.long,fun n => (h.test n).rotate hc a,fun x => h.limit (move a x),
    h.cell.shift a,h.value.congr' (Eventually.of_forall fun n => ?_)⟩
  obtain ⟨hl,hq⟩ := (h.test n).norms hc
  exact (cubic_rotate (h.test n).allowed hl hq a).symm

end Expanding
end Tangential

