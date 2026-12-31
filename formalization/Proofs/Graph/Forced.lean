module
public import Proofs.Graph.Jacobi

/-! Rapid decrease for a bounded Jacobi field with a rapidly decreasing
source. Uniform in the potential as long as its negative part relative
to the upper state is bounded by the same constant. -/
public noncomputable section
namespace Tangential
open Set Rates Galerkin
open scoped ContDiff
variable {V : Line} {f g w : Field} {M B T b : ℝ}

lemma forced_exp_side (hf : ContDiff ℝ 2 f) (hB : 0 < B) (hT : 0 ≤ T)
    (hb : 0 < b) (hm : ∀ x, f x ≤ B)
    (he : ∀ x, T < |x.1| → B*Real.exp (-b*|x.1|) ≤ f x → b^2 * f x ≤ lap f x) :
    ∀ x, f x ≤ (B * Real.exp (b*T)) * Real.exp (-b * |x.1|) := by
  have aux (q : ℝ) (hq : |q| = b) : ∀ x, f x ≤ expLine B (b*T) q x.1 := by
    let u := liftLine (expLine B (b*T) q)
    have hu : ContDiff ℝ 2 u := contDiff_line (by unfold expLine; fun_prop)
    have hg : ContDiff ℝ 2 (f-u) := hf.sub hu
    intro x
    apply sub_nonpos.mp
    refine compare_nonpos isClosed_univ hg.continuous.continuousOn (fun _ _ => hg.contDiffAt)
      ⟨B, fun y _ => (sub_le_self (f y) (show 0 ≤ u y from
        mul_nonneg hB.le (Real.exp_pos _).le)).trans (hm _)⟩ (by simp) ?_ x (mem_univ x)
    intro a ha
    refine ⟨b^2*a,by positivity,fun y _ hy => ?_⟩
    have hq' : -b*|y.1| ≤ q*y.1 := by
      rw [neg_mul,← hq,← abs_mul]; exact neg_abs_le _
    have ht : T < |y.1| := by
      by_contra! ht
      have hh : 0 ≤ b*T+q*y.1 := by linarith [mul_le_mul_of_nonneg_left ht hb.le]
      have hh' : B ≤ u y := le_mul_of_one_le_right hB.le (Real.one_le_exp_iff.mpr hh)
      rw [Pi.sub_apply] at hy
      linarith [hm y]
    have hle : B*Real.exp (-b*|y.1|) ≤ f y :=
      le_trans (show _ ≤ u y from mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [mul_nonneg hb.le hT])) hB.le)
        (sub_nonneg.mp (ha.le.trans hy))
    rw [lap_sub hf.contDiffAt hu.contDiffAt]
    have hh : lap u y = b^2*u y := by
      unfold u
      rw [expLine_lap,show q^2 = b^2 by rw [← hq,sq_abs]]; rfl
    rw [hh]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg b)).trans
      (by rw [Pi.sub_apply,mul_sub]; exact sub_le_sub (he y ht hle) le_rfl)
  intro x
  rw [mul_assoc,← Real.exp_add]
  rcases le_total 0 x.1 with hp|hn
  · rw [abs_of_nonneg hp]; exact aux (-b) (by simp [abs_of_pos hb]) x
  rw [abs_of_nonpos hn,neg_mul_neg]
  exact aux b (abs_of_pos hb) x

theorem forced_exp (hV : IsUpper V) (hf : ContDiff ℝ 2 f) (hw : Uniform univ w M)
    (hB : 0 < B) (hb : 0 < b) (hm : Uniform univ f B)
    (hg : ∀ x, |g x| ≤ B * Real.exp (-b*|x.1|))
    (he : ∀ x, lap f x = 2*(V x.1-w x)*f x-g x) :
    ∀ x, |f x| ≤ (B * Real.exp (b*(b^2+|M|+1))) * Real.exp (-b * |x.1|) := by
  have aux (v z : Field) (hv : ContDiff ℝ 2 v) (hv' : ∀ x, v x ≤ B)
      (hz : ∀ x, z x ≤ B*Real.exp (-b*|x.1|))
      (eq : ∀ x, lap v x = 2*(V x.1-w x)*v x-z x) :=
    forced_exp_side hv hB (show 0 ≤ b^2+|M|+1 by positivity) hb hv' (by
      intro x hx h
      rw [eq]
      have hp : 0 < v x := (mul_pos hB (Real.exp_pos _)).trans_le h
      have h1 : b^2+1 ≤ 2*(V x.1-w x) := by
        linarith [hV.above x.1,hw x trivial,le_abs_self (w x),le_abs_self M,sq_nonneg b]
      linarith only [mul_le_mul_of_nonneg_right h1 hp.le,h,hz x])
  intro x
  refine abs_le.mpr ⟨neg_le.mp (aux (-f) (-g) hf.neg
    (fun y => (neg_le_abs _).trans (hm y trivial)) (fun y => (neg_le_abs _).trans (hg y)) ?_ x),
    aux f g hf (fun y => (le_abs_self _).trans (hm y trivial)) (fun y =>
      (le_abs_self _).trans (hg y)) he x⟩
  intro y
  rw [← neg_one_smul ℝ f,lap_smul]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.neg_apply,he]
  ring

end Tangential
