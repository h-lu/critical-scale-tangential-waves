module
public import Proofs.PhaseInterior.Quotient

/-! Differentiating a rapidly decreasing family on the whole normal line. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseOrbit PhaseInterior
open PhaseDecay hiding wave

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {u v : E → Line} {p : E} {a B t : ℝ}

def total (u : E → Line) := fun p => ∫ s, u p s

variable (hu : Param U u) (hp : p ∈ U)
include hu hp

lemma integrable : Integrable (u p) := by
  obtain ⟨B,hB,h⟩ := hu.fast p hp 1 one_pos
  exact ((exp_abs_int one_pos).const_mul B).mono'
    (hu.base.normal_cont hp).aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact h.self_of_nhds s)

lemma square : MemLp (u p) 2 := by
  refine (memLp_two_iff_integrable_sq (hu.base.normal_cont hp).aestronglyMeasurable).mpr ?_
  simpa only [sq] using! integrable (hu.mul hu) hp

variable [FiniteDimensional ℝ E]

lemma dominating : ∃ B : ℝ, 0 < B ∧ ∀ᶠ q in 𝓝 p,
    ∀ s : ℝ, ‖PhaseDecay.grad u (q,s)‖ ≤ B * exp (-1*|s|) := by
  let b := Module.finBasis ℝ E
  choose C hC hh using fun i => (hu.next (b i)).fast p hp 1 one_pos
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
    mul_nonneg (PhaseJoint.cost_nonneg b i) (hC i).le)
  refine ⟨_,add_pos_of_nonneg_of_pos hn one_pos,?_⟩
  filter_upwards [eventually_all.mpr hh] with q hq s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lt_add_one _).le (exp_pos _).le)
  rw [Finset.sum_mul]
  refine (PhaseJoint.basis_bound b _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hq i s) (PhaseJoint.cost_nonneg b i)

lemma total_derivative :
    HasFDerivAt (total u) (∫ s, PhaseDecay.grad u (p,s)) p ∧
    Integrable (fun s => PhaseDecay.grad u (p,s)) := by
  obtain ⟨B,hB,hb⟩ := dominating hu hp
  have hm : Continuous (fun s => PhaseDecay.grad u (p,s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hu.grad.continuousAt ((hu.opened.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hs : {q | q ∈ U ∧ ∀ s, ‖PhaseDecay.grad u (q,s)‖ ≤ B * exp (-1*|s|)} ∈ 𝓝 p :=
    inter_mem (hu.opened.mem_nhds hp) hb
  have hi := (exp_abs_int one_pos).const_mul B
  refine ⟨?_,hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb.self_of_nhds)⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=u)
    (F':=fun q s => PhaseDecay.grad u (q,s)) hs
    (by filter_upwards [hu.opened.mem_nhds hp] with q hq using
      (hu.base.normal_cont hq).aestronglyMeasurable)
    (integrable hu hp) hm.aestronglyMeasurable
    (Eventually.of_forall fun s q hq => hq.2 s) hi
    (Eventually.of_forall fun s q hq => (hu.base.diff hq.1 s).hasFDerivAt)

lemma total_step (v : E) :
    fderiv ℝ (total u) p v = total (step v u) p := by
  obtain ⟨hd,hi⟩ := total_derivative hu hp
  rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
  rfl

omit hp in
lemma total_smooth : ContDiffOn ℝ ∞ (total u) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hq => (total_derivative hu hq).1.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hu.opened,contDiffOn_clm_apply]
    exact ⟨fun _ hq => (total_derivative hu hq).1.differentiableAt.differentiableWithinAt,
      by simp,fun v => (ih (hu.next v)).congr fun _ hq => total_step hu hq v⟩

lemma total_reg : ContDiffAt ℝ ∞ (total u) p :=
  (total_smooth hu).contDiffAt (hu.opened.mem_nhds hp)

end Tangential.PhaseLine
