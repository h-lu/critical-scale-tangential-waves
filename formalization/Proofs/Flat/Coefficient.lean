module
public import Proofs.Flat.Orbit
public import Proofs.Wall.Multiply

/-! Translation of a smooth bounded chart coefficient is smooth for
the uniform norm when its tangential derivatives are bounded. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {a b : SupField}

def move (a : SupField) (t : ℝ) : SupField :=
  a.compContinuous ⟨slide t,(slide_smooth _).continuous⟩

lemma move_apply (a : SupField) (t : ℝ) (p : Pt) : move a t p = a (slide t p) := rfl
lemma move_zero (a : SupField) : move a 0 = a :=
  BoundedContinuousFunction.ext fun p => by rw [move_apply,slide_zero]

lemma T_mult (a : SupField) (u : M) (t : ℝ) : T t (mult a u) = mult (move a t) (T t u) :=
  Lp.ext ((T_rep (mult_ae a u) t).trans (mult_rep (move a t) (T_ae t u)).symm)

def Step (a b : SupField) := ∀ p : Pt, ∀ t : ℝ,
    HasDerivAt (fun s => a (slide s p)) (b (slide t p)) t

lemma step_of_dx (ha : Differentiable ℝ (a : Field)) (he : dx a = (b : Field)) :
    Step a b := by
  intro p t
  have h := slice_x ha (slide t p)
  rw [he] at h
  simpa only [Function.comp_def,slide,mul_one] using!
    h.comp t ((hasDerivAt_id' t).const_add p.1)

lemma Step.cont (h : Step a b) : Continuous (move a) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).sub_const s
  rw [sub_self] at ht
  have hh := ht.norm.const_mul ‖b‖
  rw [norm_zero,mul_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hh
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro p
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (h p r).differentiableAt)
    (fun r _ => by rw [(h p r).deriv]; exact b.norm_coe_le_norm _)
    convex_univ (mem_univ s) (mem_univ t)

lemma Step.deriv (h : Step a b) (hb : Continuous (move b)) (s : ℝ) :
    HasDerivAt (move a) (move b s) s := by
  have he : move a = fun t => (∫ r in (0:ℝ)..t, move b r) + a := by
    funext t
    apply BoundedContinuousFunction.ext
    intro p
    let ev : SupField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ p
    have hi := ev.intervalIntegral_comp_comm (hb.intervalIntegrable (μ:=volume) (0:ℝ) t)
    have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h p r)
      ((ev.continuous.comp hb).intervalIntegrable (0:ℝ) t)
    change a (slide t p) = ev (∫ r in (0:ℝ)..t, move b r) + a p
    rw [← hi]
    change _ = (∫ r in (0:ℝ)..t, b (slide r p)) + a p
    rw [hr,slide_zero,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt).add_const _

lemma smooth_move (A : ℕ → SupField) (h : ∀ i, Step (A i) (A (i+1))) (i : ℕ) :
    ContDiff ℝ ∞ (move (A i)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing i with
  | zero => simpa using (h i).cont
  | succ n ih =>
    have hd := (h i).deriv (h _).cont
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt,by simp,by
      rw [show deriv (move (A i)) = move (A (i+1)) from funext fun t => (hd t).deriv]
      exact ih _⟩

end Tangential.Wall.Flat
