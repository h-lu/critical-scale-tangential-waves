module
public import Proofs.Tail.Projection

/-! The scalar Green identity on a finite interval, with the exact
factor from both ends of a centered period. -/
public noncomputable section
namespace Tangential.Tail
open Set Filter MeasureTheory Real
open scoped Topology
variable {p q g φ : Line} {ν T : ℝ} {c : Cells} {W : Field}

lemma green (hp : ∀ z, HasDerivAt p (q z) z)
    (hq : ∀ z, HasDerivAt q (ν^2*p z-g z) z) (hg : Continuous g) (u v : ℝ) :
    (∫ z in u..v, exp (ν*z)*g z) =
      exp (ν*v)*(ν*p v-q v) - exp (ν*u)*(ν*p u-q u) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z => exp (ν*z)*(ν*p z-q z)) (fun z _ => ?_)
    ((Continuous.mul (by fun_prop) hg).intervalIntegrable _ _)
  convert ((hasDerivAt_id' z).const_mul ν).exp.fun_mul
    (((hp z).const_mul ν).sub (hq z)) using 1
  simp only [Pi.sub_apply]
  ring

lemma wave_green (hc : c.Lines) (hm : LineMode c.upper (ν^2) φ)
    (h : PositiveCell c.upper W) (u v : ℝ) :
    (∫ z in u..v, exp (ν*z)*source φ W z) =
      exp (ν*v)*(ν*proj φ W v-proj φ (dy W) v) -
      exp (ν*u)*(ν*proj φ W u-proj φ (dy W) u) := by
  obtain ⟨hw,_,hy,_,_,hyy⟩ := h.normals hc.isUpper
  have hφ := hm.decay hc.isUpper.confines
  refine green (proj_deriv (h.1.1.differentiable (by decide)) hw hy hφ)
    (fun z => ?_) (source_cont hc hm h) _ _
  rw [← equation hc hm h]
  exact proj_deriv (diff_dy h.1.1) hy hyy hφ z

lemma wave_neumann (h : Wave c.upper W T) (φ : Line) :
    proj φ (dy W) (T/2) = 0 := by simp [proj,h.dy_half]

lemma wave_integral (hc : c.Lines) (hm : LineMode c.upper (ν^2) φ)
    (h : Wave c.upper W T) :
    (∫ z in -(T/2)..T/2, exp (ν*z)*source φ W z) =
      ν*(1-exp (-ν*T))*exp (ν*(T/2))*proj φ W (T/2) := by
  have he : proj φ W (-(T/2)) = proj φ W (T/2) := by simp only [proj,h.2.2.2.1 _ _]
  have hd : proj φ (dy W) (-(T/2)) = 0 := by
    simp [proj,h.2.2.2.1.odd (h.1.1.1.differentiable (by decide)),h.dy_half]
  rw [wave_green hc hm h.1,wave_neumann h,hd,he,show ν*-(T/2) = -ν*T+ν*(T/2) by ring,
    exp_add]
  ring

lemma proj_pos (hc : c.Lines) (hw : PositiveCell c.upper W) (z : ℝ) :
    0 < proj c.φplus W z :=
  ((hw.normal_decay hc.isUpper).prod (hc.upper_mode.1.decay hc.isUpper.confines)).positive
    (z:=z) (fun s => mul_pos (hw.2.2 _) (hc.upper_mode.2.2 s))

lemma source_pos (hc : c.Lines) (hw : PositiveCell c.upper W) (z : ℝ) :
    0 < source c.φplus W z :=
  ((hw.normal_decay hc.isUpper).sq.prod (hc.upper_mode.1.decay hc.isUpper.confines)).positive
    (z:=z) (fun s => mul_pos (pow_pos (hw.2.2 _) _) (hc.upper_mode.2.2 s))

lemma proj_growth (hc : c.Lines) (h : Wave c.upper W T) (z : ℝ) :
    exp (-c.μ*|z|)*proj c.φplus W (z+T/2) ≤ proj c.φplus W (T/2) := by
  let p := proj c.φplus W
  let q := proj c.φplus (dy W)
  have hp := proj_pos hc h.1
  have hq (t : ℝ) (ht : T/2 ≤ t) : q t - c.μ*p t ≤ 0 := by
    have hi := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht
      (fun s => (mul_pos (exp_pos (c.μ*s)) (source_pos hc h.1 s)).le)
    rw [wave_green hc hc.upper_mode.1 h.1,wave_neumann h,sub_zero] at hi
    exact sub_nonpos.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (le_trans (mul_pos (exp_pos _) (mul_pos hc.mu_pos (hp (T/2)))).le
        (sub_nonneg.mp hi)) (exp_pos _)))
  obtain ⟨hw,_,hy,_⟩ := h.1.normals hc.isUpper
  have hd (t : ℝ) : HasDerivAt (fun t => exp (-c.μ*(t-T/2))*p t)
      (exp (-c.μ*(t-T/2))*(q t-c.μ*p t)) t := by
    convert (((hasDerivAt_id' t).sub_const (T/2)).const_mul (-c.μ)).exp.fun_mul
      (proj_deriv (h.1.1.1.differentiable (by decide)) hw hy
        (hc.upper_mode.1.decay hc.isUpper.confines) t) using 1
    unfold p q; ring
  have hf : Differentiable ℝ (fun t => exp (-c.μ*(t-T/2))*p t) := fun t => (hd t).differentiableAt
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici (T/2)) hf.continuous.continuousOn
    hf.differentiableOn (fun t ht => (hd t).deriv.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hq t (interior_subset ht))))
  have he : p (z+T/2) = p (|z|+T/2) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
    rw [abs_of_nonpos hz]
    have hi := h.2.2.2.1.shift_half h.2.2.1
    unfold p proj
    simp only [show ∀ s, W (s,-z+T/2) = W (s,z+T/2) from fun s => hi s z]
  change _ * p _ ≤ _
  rw [he]
  have hl : T/2 ≤ |z|+T/2 := le_add_of_nonneg_left (abs_nonneg z)
  simpa only [add_sub_cancel_right,sub_self,mul_zero,exp_zero,one_mul,p] using
    ha self_mem_Ici hl hl

end Tangential.Tail
