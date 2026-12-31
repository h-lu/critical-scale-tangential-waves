module
public import Proofs.PhaseStep.Recursion
public import Proofs.Expansion.Weighted
public import Proofs.SectionCut.Jacobian

/-! The upper-state coefficients act on every rapidly decreasing family. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

structure Source (g : Geometry) (u : Field) : Prop where
  smooth : ContDiff ℝ ∞ u
  period : ∀ y s, u (y+g.ell,s) = u (y,s)
  bound : ∀ i j, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ y s : ℝ,
    |mixed u i j (y,s)| ≤ C * (1+|s|)^N

def lift (u : Field) : Data := fun p s => u (p.2.1,s)

lemma step_lift (hu : ContDiff ℝ ∞ u) (v : Point) (r : ℝ) :
    step v (r • lift u) = (r*v.2.1) • lift (dx u) := by
  funext p s
  have hd := hu.differentiable (by simp) (p.2.1,s)
  let e := fun y : Point => (y.2.1,s)
  have he : DifferentiableAt ℝ e p := by unfold e; fun_prop
  change fderiv ℝ (fun y => r * (u ∘ e) y) p v = r * v.2.1 * dx u (p.2.1,s)
  rw [fderiv_const_mul (hd.comp p he),fderiv_comp p hd he,smul_apply,
    ContinuousLinearMap.comp_apply,dx_eq hd]
  have hh : fderiv ℝ e p v = v.2.1 • ((1,0) : Pt) := by
    have he' := ((hasFDerivAt_id p (𝕜:=ℝ)).snd.fst.prodMk (hasFDerivAt_const s p (𝕜:=ℝ)))
    change fderiv ℝ (fun y : Point => ((id y).2.1,s)) p v = _
    rw [he'.fderiv]
    simp
  rw [hh,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma Source.reg (hu : Source g u) (i j : ℕ) : ContDiff ℝ ∞ (mixed u i j) := by
  rw [mixed_eq]
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    induction j with
    | zero => exact hu.smooth
    | succ j ih => rw [Function.iterate_succ_apply']; exact dy_smooth ih
  | succ i ih => rw [Function.iterate_succ_apply']; exact dx_smooth ih

lemma Source.factors (hu : Source g u) (hg : g.Admissible) (c : Cells) (n i j : ℕ) (r : ℝ) :
    Factors (band g c) n (r • lift (mixed u i j)) := by
  induction n generalizing i r with
  | zero =>
    have hd := hu.reg i j
    refine ⟨open_band hg _,fun p _ s => ?_,?_,fun p _ => ?_⟩
    · change ContDiffAt ℝ ∞ (fun q : Point => r * mixed u i j (q.2.1,s)) p
      fun_prop
    · change ContinuousOn (fun q : Point × ℝ => r * mixed u i j (q.1.2.1,q.2)) _
      exact Continuous.continuousOn (by fun_prop)
    obtain ⟨C,hC,N,hb⟩ := hu.bound i j
    obtain ⟨D,hD,hd⟩ := Wall.Expansion.weight one_pos N
    refine ⟨1,zero_le_one,(|r|+1)*C*D,by positivity,Eventually.of_forall fun q s => ?_⟩
    have he := hd s
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at he
    change |r * mixed u i j (q.2.1,s)| ≤ _
    rw [abs_mul, mul_assoc _ D, mul_assoc]
    exact mul_le_mul (by linarith) ((hb _ _).trans (mul_le_mul_of_nonneg_left he hC.le))
      (abs_nonneg _) (by positivity)
  | succ n ih =>
    refine ⟨ih i r,fun v => ?_⟩
    rw [step_lift (hu.reg i j),← show mixed u (i+1) j = dx (mixed u i j) by
      rw [mixed_eq,mixed_eq,Function.iterate_succ_apply']]
    exact ih _ _

lemma Source.power (hu : Source g u) (hg : g.Admissible) (c : Cells) (n j : ℕ) :
    Power (band g c) n (lift (dy^[j] u)) := by
  have hd : ContDiff ℝ ∞ (dy^[j] u) := by
    simpa only [mixed_eq,Function.iterate_zero_apply] using hu.reg 0 j
  induction n generalizing j with
  | zero =>
    intro m
    simpa only [one_smul,mixed_eq,Function.iterate_zero_apply] using hu.factors hg c m 0 j 1
  | succ n ih =>
    refine ⟨ih j hd,fun p _ s => ?_,?_⟩
    · have h : DifferentiableAt ℝ (lift (dy^[j] u) p) s := by
        exact (hd.differentiable (by simp) (p.2.1,s)).comp s
          (f:=fun t : ℝ => (p.2.1,t)) (by fun_prop)
      exact h.hasDerivAt
    · have he : dn (lift (dy^[j] u)) = lift (dy^[j+1] u) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [he]
      apply ih
      rw [Function.iterate_succ_apply']
      exact dy_smooth hd

lemma Source.coeff (hu : Source g u) (hg : g.Admissible) (c : Cells) :
    Coeff g c (lift u) := by
  refine ⟨fun {w} hw => ⟨fun n => (hu.power hg c n 0).times (hw.family n),fun p => ?_⟩,
    fun _ _ _ => rfl⟩
  funext s
  simp only [Pi.mul_apply,hw.periodic]
  simp only [lift,translated,hu.period]

end Tangential.PhaseUpper
