module
public import Proofs.Weak.Cutoff

/-! Bounded differentiable multipliers for distributional first derivatives.
In particular, these identities require no trace choice at the period seam. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {t : Option ℝ} {e : Pt} {f g f' g' : Field}

lemma BoundedField.add (hf : BoundedField f) (hg : BoundedField g) :
    BoundedField (f+g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨B+C,fun x hx => (abs_add_le _ _).trans (add_le_add (hB x hx) (hC x hx))⟩
lemma BoundedField.mul (hf : BoundedField f) (hg : BoundedField g) :
    BoundedField (f*g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B*C,fun x hx => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hB x hx) (hC x hx) (abs_nonneg _) ((abs_nonneg _).trans (hB _ hx))

lemma bounded_const (a : ℝ) : BoundedField (fun _ => a) := ⟨|a|,fun _ _ => le_rfl⟩
lemma NormalDecay.bounded (h : NormalDecay f) : BoundedField f := by
  obtain ⟨C,_,hC⟩ := (h.2 1 one_pos).mono (by norm_num : -(1:ℝ) ≤ 0)
  exact ⟨C,fun x _ => by simpa using hC () x⟩

lemma localL2_cont (h : Continuous f) : localL2 f := by
  intro K hK
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    ((show Continuous (fun x => f x ^ 2) from h.pow 2).continuousOn.integrableOn_compact hK)

lemma BoundedField.l2_mul (hb : BoundedField f) (hc : Continuous f) {μ : Measure Pt}
    (hi : MemLp g 2 μ) : MemLp (f*g) 2 μ := by
  obtain ⟨B,hB⟩ := hb
  apply (hi.const_mul B).of_le (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hB x trivial).trans (le_abs_self B)) (abs_nonneg _)

structure Multiplier (t : Option ℝ) (e : Pt) (f f' : Field) : Prop where
  weak : Partial e f f'
  val : Allowed t f
  der : Allowed t f'
  valC : Continuous f
  derC : Continuous f'
  valB : BoundedField f
  derB : BoundedField f'

namespace Multiplier
lemma x (hf : ContDiff ℝ 1 f) (ha : Allowed t f) (hb : BoundedField f)
    (hx : BoundedField (dx f)) : Multiplier t (1,0) f (dx f) :=
  ⟨(weak_jet_iff.mp (jet_weak hf)).1,ha,ha.dx,hf.continuous,
    (contDiff_dx (m := 0) hf (by decide)).continuous,hb,hx⟩
lemma y (hf : ContDiff ℝ 1 f) (ha : Allowed t f) (hb : BoundedField f)
    (hy : BoundedField (dy f)) : Multiplier t (0,1) f (dy f) :=
  ⟨(weak_jet_iff.mp (jet_weak hf)).2,ha,ha.dy (hf.differentiable one_ne_zero),hf.continuous,
    (contDiff_dy (m := 0) hf (by decide)).continuous,hb,hy⟩

variable (h : Multiplier t e f f')
include h

lemma mul (hg : FormPartial t e g g') :
    FormPartial t e (f*g) (f'*g+f*g') :=
  ⟨partial_mul h.weak hg.weak (localL2_cont h.valC) (localL2_cont h.derC) hg.loc_val hg.loc_der,
    h.val.mul hg.val,(h.der.mul hg.val).add (h.val.mul hg.der),
    h.valB.l2_mul h.valC hg.valL2,
    (h.derB.l2_mul h.derC hg.valL2).add (h.valB.l2_mul h.valC hg.derL2)⟩

lemma square (hg : FormPartial t e g g') :
    IntPartial t e (f*g*g) ((f'*g+f*g')*g+(f*g)*g') := (h.mul hg).mul hg

end Multiplier

end Tangential

