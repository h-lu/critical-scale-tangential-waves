module
public import Proofs.Cubic.Resolvent

/-! Recovery of the inhomogeneous pointwise equation on the whole line. -/
public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff
variable {A : Weight} {u : graph A} {κ : ℝ} {f : H} {g : Line}

lemma Resolves.second (h : Resolves u κ f) (hf : ⇑f =ᵐ[volume] g) (hg : Continuous g) :
    Weak (D A u) (rhs u κ - g) := by
  refine (weak_iff (loc _) ((cont_rhs u κ).sub hg).locallyIntegrable).mpr fun φ => ?_
  have he := h (embed A φ)
  rw [real_inner_comm,real_inner_comm (J A (embed A φ)),
    real_inner_comm (J A (embed A φ)) f,graph_inner,J_embed,D_embed,M_embed] at he
  have hm : ⇑(M A u) =ᵐ[volume] fun t => A t * rep u t :=
    (weight_ae u).trans (EventuallyEq.rfl.mul (rep_ae u))
  rw [inner_ae (test_ae _) (rep_ae _),inner_ae (testD_ae _) EventuallyEq.rfl,
    inner_ae (testW_ae _ _) hm,inner_ae (test_ae _) hf] at he
  let p : Line := fun t => φ.1 t * rep u t
  let q : Line := fun t => A t * φ.1 t * (A t * rep u t)
  have hp : Integrable p :=
    (φ.2.1.continuous.mul (rep_cont u)).integrable_of_hasCompactSupport φ.2.2.mul_right
  have hq : Integrable q := ((A.continuous.mul φ.2.1.continuous).mul
    (A.continuous.mul (rep_cont u))).integrable_of_hasCompactSupport φ.2.2.mul_left.mul_right
  have hs : Integrable (fun t => φ.1 t * g t) :=
    (φ.2.1.continuous.mul hg).integrable_of_hasCompactSupport φ.2.2.mul_right
  have eq : (fun t => φ.1 t * (rhs u κ - g) t) = fun t => p t + q t - κ * p t - φ.1 t*g t := by
    funext t; simp only [Pi.sub_apply,p,q,rhs]; ring
  have hi : Integrable (fun t => p t + q t) := hp.add hq
  have hj : Integrable (fun t => p t + q t - κ * p t) := hi.sub (hp.const_mul κ)
  rw [eq,integral_sub hj hs,integral_sub hi (hp.const_mul κ),integral_add hp hq,integral_const_mul]
  unfold p q
  linarith

lemma Resolves.classical (h : Resolves u κ f) (hf : ⇑f =ᵐ[volume] g) (hg : Continuous g) :
    ContDiff ℝ 2 (rep u) ∧ deriv (deriv (rep u)) = rhs u κ - g := by
  have hc := (cont_rhs u κ).sub hg
  obtain ⟨v,he,hv⟩ := classical_of_weak (h.second hf hg) hc
  have hd : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hr (t : ℝ) : HasDerivAt (rep u) (v t) t := by
    have he' : rep u = fun y => (exists_primitive u).choose + ∫ s in (0:ℝ)..y, v s := by
      funext y
      unfold rep
      rw [intervalIntegral.integral_congr_ae (g := v) (he.mono fun _ h _ => h)]
    rw [he']
    exact (intervalIntegral.integral_hasDerivAt_right (hd.continuous.intervalIntegrable _ _)
      (hd.continuous.stronglyMeasurableAtFilter _ _) hd.continuous.continuousAt).const_add _
  have hh : deriv (rep u) = v := funext fun t => (hr t).deriv
  have hh' : deriv v = rhs u κ - g := funext fun t => (hv t).deriv
  refine ⟨?_,by rw [hh,hh']⟩
  change ContDiff ℝ ((0+1)+1) (rep u)
  rw [contDiff_succ_iff_deriv,hh,contDiff_succ_iff_deriv,hh',contDiff_zero]
  exact ⟨fun t => (hr t).differentiableAt,by simp,hd,by simp,hc⟩

theorem Resolves.zEquation {c : Cells} (hc : c.Lines) {d t : ℝ}
    (hd : ∀ s, 1+A s^2 = 2*c.lower s+d)
    (h : Resolves u (d-t*c.a) hc.sqVec) : c.ZEquation t (rep u) := by
  obtain ⟨hr,he⟩ := h.classical hc.sqVec_ae (hc.phi_smooth.continuous.pow 2)
  refine ⟨hr,(Lp.memLp _).ae_eq (rep_ae u),fun s => ?_⟩
  rw [he,Pi.sub_apply,rhs,hd]
  ring

end Tangential.LineForm
