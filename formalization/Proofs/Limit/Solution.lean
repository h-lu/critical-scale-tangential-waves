module
public import Proofs.Limit.Maximum

/-! The limit solves the original equation, is strictly positive, and
has a form inequality on the entire weak domain. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory Set Filter
open scoped ContDiff Topology
variable {c : Cells} {T : ℝ} {f W : Field} {F : ℕ → Field} {s : ℕ → Finset Index} {b : Frame c T}

def rescaled (T : ℝ) (f : Field) := (cubic T f)⁻¹ • f

namespace Maximizers
variable (h : Maximizers b s F f)
include h

lemma equation : ContDiff ℝ 2 f ∧ A c.upper f = (cubic T f)⁻¹ • (f*f) := by
  have hp := h.periodic
  have ha : Allowed (some T) f := ⟨b.pos,hp⟩
  let G : ℂ × ℝ → ℝ := fun p => 2*c.upper (coord p.1).1*p.2 - (cubic T f)⁻¹*(p.2*p.2)
  have hg : ContDiff ℝ 1 G := by
    have hv := b.lines.isUpper.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    exact ((contDiff_const.mul (hv.comp (contDiff_fst.comp (coord.contDiff.comp contDiff_fst)))).mul
      contDiff_snd).sub (contDiff_const.mul (contDiff_snd.mul contDiff_snd))
  exact poisson_limit b.lines.isUpper.smooth h.regular h.mass h.operator h.continuous hp
    ((h.continuous.mul h.continuous).const_smul _) ((ha.mul ha).smul _).2 hg (fun _ => rfl)

lemma pde : DeficitPDE c.upper (rescaled T f) := by
  refine ⟨h.equation.1.const_smul (cubic T f)⁻¹,fun x => ?_⟩
  have he := congrFun h.equation.2 x
  rw [rescaled,lap_smul]
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,liftLine] at he ⊢
  linear_combination (cubic T f)⁻¹ * he

lemma positive_cell : PositiveCell c.upper (rescaled T f) := by
  obtain ⟨C,hC⟩ := h.bounded
  have hb : BoundedField (rescaled T f) := by
    refine ⟨|(cubic T f)⁻¹| * C,fun x _ => ?_⟩
    rw [rescaled,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x trivial) (abs_nonneg _)
  refine (h.pde.alternative hb b.lines.isUpper.continuous
    (fun s => (b.lines.isUpper.pos s).le)).resolve_left ?_
  intro he
  have hz : f = 0 := (smul_eq_zero.mp he).resolve_left (inv_ne_zero h.positive.ne')
  exact h.positive.ne' (by rw [hz]; simp [cubic,tri,pair])

lemma allowed : Allowed (some T) (rescaled T f) :=
  Allowed.smul (show Allowed (some T) f from ⟨b.pos,h.periodic⟩) _

lemma cubic_value : cubic T (rescaled T f) = (cubic T f)⁻¹^2 := by
  have h0 := h.positive.ne'
  rw [rescaled,cubic_smul]
  field_simp

end Maximizers

lemma shift_form (hc : c.Lines) (hw : PositiveCell c.upper W)
    {v : Jet} (hv : CellForm (some T) v) :
    cellQ (some T) (c.U W) v =
      cellQ (some T) (liftLine c.upper) v - 2*tri T v.1 v.1 W := by
  obtain ⟨C,hC⟩ := hw.2.1
  have hi : IntegrableOn (fun x => v.1 x*v.1 x*W x) (region (some T)) :=
    (hv.l2.integrable_mul hv.l2).mul_bdd hw.1.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x trivial))
  rw [q_eq,q_eq,tri,pair]
  simp only [Pi.mul_apply]
  rw [← integral_const_mul,← integral_sub (hv.int_density hc.1.lift) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [density,Cells.U,Pi.sub_apply]; ring

lemma Maximizers.stability (h : Maximizers b s F f) {v : Jet}
    (hv : CellForm (some T) v) (ho : pair (some T) v.1 (f*f) = 0) :
    0 ≤ cellQ (some T) (c.U (rescaled T f)) v := by
  have he := h.quadratic v hv
  rw [show tri T f f v.1 = 0 from (pair_comm ..).trans ho] at he
  rw [shift_form b.lines h.positive_cell hv,rescaled,tri_smul]
  have hm := h.positive
  apply sub_nonneg.mpr
  rw [← mul_assoc,mul_comm (2:ℝ),mul_assoc,inv_mul_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ hm
  linarith only [he]

end Tangential.Galerkin

