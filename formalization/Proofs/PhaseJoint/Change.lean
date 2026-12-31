module
public import Proofs.PhaseJoint.Rules

/-! Change of parameter and positive normal scale, with the derivative formula and uniform decay. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {A : D → E}
  {V : Set D} {r : D → ℝ} {q : D}

def pull (A : D → E) (r : D → ℝ) (f : E → Line) (q : D) (s : ℝ) :=
  f (A q) (r q*s)

structure Change (V : Set D) (U : Set E) (A : D → E) (r : D → ℝ) : Prop where
  opened : IsOpen V
  into : MapsTo A V U
  smooth : ∀ q ∈ V, ContDiffAt ℝ ∞ A q
  scale : ∀ q ∈ V, ContDiffAt ℝ ∞ r q
  pos : ∀ q ∈ V, 0 < r q

variable (c : Change V U A r)
include c

lemma Change.fast (h : Fast U f) : Fast V (pull A r f) := by
  intro q hq a ha
  let b := r q/2
  have hr : 0 < r q := c.pos q hq
  have hb : 0 < b := half_pos hr
  obtain ⟨C,hC,hb'⟩ := h _ (c.into hq) (a/b) (div_pos ha hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [(c.smooth q hq).continuousAt.eventually hb',
    (c.scale q hq).continuousAt.eventually (le_mem_nhds (half_lt_self hr))]
    with x hx hxr s
  refine (hx (r x*s)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
  rw [abs_mul,abs_of_pos (hb.trans_le hxr),← mul_assoc,neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ((div_mul_cancel₀ a hb.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hxr (div_pos ha hb).le))) (abs_nonneg _)

lemma Change.base [FiniteDimensional ℝ E] (h : Family U f) : Base V (pull A r f) := by
  refine ⟨c.opened,fun x hx s =>
    (smoothAt h (c.into hx) (r x*s)).comp x (f:=fun y => (A y,r y*s))
      ((c.smooth x hx).prodMk ((c.scale x hx).mul contDiffAt_const)),
    fun z hz => ?_,c.fast h.param.fast⟩
  exact ((h.param.base.at_point (c.into hz.1) (r z.1*z.2)).comp (f:=fun y : D × ℝ => (A y.1,r y.1*y.2))
    (((c.smooth z.1 hz.1).continuousAt.comp continuousAt_fst).prodMk
      (((c.scale z.1 hz.1).continuousAt.comp continuousAt_fst).mul continuousAt_snd))).continuousWithinAt

lemma Change.step (h : Family U f) (hq : q ∈ V) (v : D) (s : ℝ) :
    PhaseDecay.step v (pull A r f) q s =
      PhaseDecay.step (fderiv ℝ A q v) f (A q) (r q*s) +
        s*fderiv ℝ r q v * dn f (A q) (r q*s) := by
  have ha := (c.smooth q hq).differentiableAt (by simp)
  have hr := (c.scale q hq).differentiableAt (by simp)
  have hd := ha.hasFDerivAt.prodMk (hr.hasFDerivAt.mul_const s)
  have he := (joint h (z:=(A q,r q*s)) (c.into hq)).comp q hd
  change fderiv ℝ ((Function.uncurry f) ∘ (fun x => (A x,r x*s))) q v = _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,total_apply]
  rfl

lemma Change.normal (h : Family U f) :
    Normal V (pull A r f) (scalar r * pull A r (dn f)) := by
  intro q hq s
  have hh := (h.normal (A q) (c.into hq) (r q*s)).comp s
    ((hasDerivAt_id' s).const_mul (r q))
  unfold pull
  simpa only [Function.comp_def,mul_one,Pi.mul_apply,scalar,mul_comm] using! hh

end Tangential.PhaseJoint
