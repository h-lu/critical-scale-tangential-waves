module
public import Proofs.Transfer.Convergence

/-! The limiting pulse has exactly one negative direction on the
unrestricted R2 weak domain. -/
public noncomputable section
namespace Tangential
open Filter MeasureTheory Galerkin
open scoped Topology
variable {c : Cells} {T : ℕ → ℝ} {F : ℕ → Field} {f W : Field}
  {v : Jet} {R M L : ℝ}

lemma Variational.second_plane (h : Variational c.upper L W) (hc : c.Lines)
    (hv : CellForm none v) (h0 : 0 ≤ R) (hs : Wrap.compact R v) (hR : 2*R < L) :
    0 ≤ cubic L W * cellQ none (c.U W) v + pair none v.1 (W*W) ^ 2 := by
  have ht := h.allowed.1
  have hu : Matched (liftLine c.upper-W) := (hc.matched_iff _).mpr (.inr h.cell)
  have he := h.second _ (Wrap.form ht hR h0 hs hv)
  rw [Wrap.q ht hR hs hv hu (h.allowed.sub_line _).2] at he
  rw [← Wrap.prod ht hR hs.1 (h.allowed.2.mul h.allowed.2)
    (hc.isUpper.product_int hv.l2 hs.1 h.cell)]
  exact he

namespace Expanding
variable (h : Expanding c.upper T F f M) (hc : c.Lines)
include h hc

lemma compact_second (hv : CellForm none v) (h0 : 0 ≤ R) (hs : Wrap.compact R v) :
    0 ≤ M * cellQ none (c.U f) v + pair none v.1 (f*f) ^ 2 := by
  apply ge_of_tendsto ((h.value.mul (h.energy hc hv)).add ((h.pairing hc hv.l2 hs.1).pow 2))
  filter_upwards [h.long.eventually (eventually_gt_atTop (2*R))] with n hn
  exact (h.test n).second_plane hc hv h0 hs hn

lemma square : L2Cell none (f*f) :=
  h.cell.2.1.l2_mul h.cell.1.1.continuous
    (by simpa only [L2Cell,region,Measure.restrict_univ] using (h.bound hc).1)

lemma second (hv : CellForm none v) :
    0 ≤ M * cellQ none (c.U f) v + pair none v.1 (f*f) ^ 2 := by
  have hu := (hc.matched_iff _).mpr (.inr h.cell)
  have hi := hv.l2.integrable_mul (h.square hc)
  have hp : Tendsto (fun n => pair none (cutJet (cutoff n) v).1 (f*f)) atTop
      (𝓝 (pair none v.1 (f*f))) := by
    have he := cutoff_lim.limit (t := none) hi
    rw [mul_one] at he
    refine he.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards with x
    simp only [cutJet,Pi.mul_apply,transverse]
    ring
  apply ge_of_tendsto (((cut_energy hu hv).const_mul M).add (hp.pow 2))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨R,h0,hs⟩ := Wrap.cut _ (cutoff_compact n) v
  exact h.compact_second hc (hv.cut (cutoff_compact n)) h0 hs

theorem index : Count ℝ (Negative none (c.U f)) 1 := by
  refine index_one_of_orthogonal hc h.cell trivial (h.square hc) (fun v hv ho => ?_)
  have he := h.second hc hv
  rw [ho,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  exact nonneg_of_mul_nonneg_right he (h.positive hc)

end Expanding
end Tangential

