module
public import Proofs.PhaseDecay.Algebra

/-! Scalar parameter coefficients, normal potentials, and finite sums. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

def scalar (a : E → ℝ) : E → Line := fun p _ => a p
def stretchLine (u : Line) : E → Line := fun _ => u

lemma smooth_scalar {a : E → ℝ} (ho : IsOpen U) (ha : ∀ p ∈ U, ContDiffAt ℝ ∞ a p) :
    Mult U (scalar a) := by
  intro n
  induction n generalizing a with
  | zero =>
    refine ⟨ho,fun p hp _ => ha p hp,fun z hz =>
      ((ha z.1 hz.1).continuousAt.comp continuousAt_fst).continuousWithinAt,?_⟩
    intro p hp
    refine ⟨0,le_rfl,|a p|+1,by positivity,?_⟩
    filter_upwards [(ha p hp).continuousAt.abs.eventually (ge_mem_nhds (lt_add_one _))]
      with y hy s
    simpa only [scalar,zero_mul,exp_zero,mul_one] using hy
  | succ n ih =>
    refine ⟨ih ha,fun v => ih (a:=fun p => fderiv ℝ a p v) (fun p hp => ?_)⟩
    exact ((ha p hp).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma Param.zero (ho : IsOpen U) : Param U (0 : E → Line) := by
  intro n
  induction n with
  | zero =>
    exact ⟨ho,fun _ _ _ => contDiffAt_const,continuousOn_const,fun _ _ _ _ =>
      ⟨1,one_pos,Eventually.of_forall fun _ _ => by simp; positivity⟩⟩
  | succ n ih =>
    exact ⟨ih,fun v => ih.congr (by intro p _; ext s; simp [step])⟩

lemma Param.scale (h : Param U f) {a : E → ℝ} (ha : ∀ p ∈ U, ContDiffAt ℝ ∞ a p) :
    Param U (scalar a*f) := (smooth_scalar h.opened ha).mul h

lemma Param.const_mul (h : Param U f) (r : ℝ) : Param U (r • f) :=
  h.scale (a:=fun _ => r) fun _ _ => contDiffAt_const

lemma Param.neg (h : Param U f) : Param U (-f) := by
  rw [← neg_one_smul ℝ f]; exact h.const_mul _

lemma Param.sub (h : Param U f) (k : Param U g) : Param U (f-g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma Param.sum {ι : Type*} {t : Finset ι} {F : ι → E → Line}
    (ho : IsOpen U) (h : ∀ i ∈ t, Param U (F i)) :
    Param U (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero ho
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma normal {u : Line} (ho : IsOpen U) (hu : Continuous u)
    (hb : Rates.Growth (fun _ : Unit => liftLine u)) : Mult U (stretchLine u) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨r,hr,B,hB,hf⟩ := hb
    exact ⟨ho,fun _ _ _ => contDiffAt_const,(hu.comp continuous_snd).continuousOn,
      fun _ _ => ⟨r,hr,B,hB,Eventually.of_forall fun _ s => hf () (s,0)⟩⟩
  | succ n ih =>
    refine ⟨ih,fun v => ?_⟩
    rw [show step v (stretchLine u) = 0 by ext; simp [step,stretchLine]]
    exact (Param.zero ho).factor _

end Tangential.PhaseDecay
