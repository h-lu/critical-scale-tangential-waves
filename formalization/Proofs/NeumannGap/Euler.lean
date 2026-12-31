module
public import Proofs.NeumannGap.Force

/-! The Euler equation in classical form, including the value at zero. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {A : Weight} {u : graph A} {g k : Line} {K : H} {κ t : ℝ}

lemma smooth_rep (h : Weak (D A u) g) (hc : Continuous g) :
    ContDiff ℝ 2 (rep u) ∧ (∀ s, deriv (deriv (rep u)) s = g s) ∧
    ⇑(D A u) =ᵐ[volume] deriv (rep u) := by
  obtain ⟨v,he,hv⟩ := classical_of_weak h hc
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
  have hh' : deriv v = g := funext fun t => (hv t).deriv
  rw [hh,hh']
  refine ⟨?_,fun _ => rfl,he⟩
  change ContDiff ℝ ((0+1)+1) (rep u)
  rw [contDiff_succ_iff_deriv,hh,contDiff_succ_iff_deriv,hh',contDiff_zero]
  exact ⟨fun t => (hr t).differentiableAt,by simp,hd,by simp,hc⟩


theorem euler (ha : ∀ s, A (-s)^2 = A s^2) (hk : ⇑K =ᵐ[volume] k) (hc : Continuous k)
    (he : ∀ s, k (-s) = k s) (hu : u ∈ pairs A)
    (h : ∀ v ∈ pairs A, ⟪u,v⟫ - κ * ⟪J A u,J A v⟫ = t * ⟪K,J A v⟫) :
    ContDiff ℝ 2 (rep u) ∧ (∀ s, deriv (deriv (rep u)) s = rhs u κ s - t * k s) ∧
    ⇑(D A u) =ᵐ[volume] deriv (rep u) := by
  let g : Line := fun s => rhs u κ s - t * k s
  have hg : Continuous g := (cont_rhs u κ).sub (continuous_const.mul hc)
  have hge : ∀ s, g (-s) = g s := by intro s; simp only [g,rhs,ha,rep_even hu,he]
  refine smooth_rep (sym_weak hu hg hge ?_) hg
  intro φ hφ
  have hh := h (embed A φ) hφ
  rw [real_inner_comm,real_inner_comm (J A (embed A φ)),real_inner_comm (J A (embed A φ)) K,
    graph_inner,J_embed,D_embed,M_embed] at hh
  have hm : ⇑(M A u) =ᵐ[volume] fun s => A s * rep u s :=
    (weight_ae u).trans (EventuallyEq.rfl.mul (rep_ae u))
  rw [inner_ae (test_ae _) (rep_ae _),inner_ae (testD_ae _) EventuallyEq.rfl,
    inner_ae (testW_ae _ _) hm,inner_ae (test_ae _) hk] at hh
  let p : Line := fun s => φ.1 s * rep u s
  let q : Line := fun s => A s * φ.1 s * (A s * rep u s)
  let r : Line := fun s => φ.1 s * k s
  have hp : Integrable p :=
    (φ.2.1.continuous.mul (rep_cont u)).integrable_of_hasCompactSupport φ.2.2.mul_right
  have hr : Integrable r :=
    (φ.2.1.continuous.mul hc).integrable_of_hasCompactSupport φ.2.2.mul_right
  have hq : Integrable q := ((A.continuous.mul φ.2.1.continuous).mul
    (A.continuous.mul (rep_cont u))).integrable_of_hasCompactSupport φ.2.2.mul_left.mul_right
  have eq : (fun s => φ.1 s * g s) = fun s => p s + q s - κ * p s - t * r s := by
    funext s; unfold p q r g rhs; ring
  change _ = -(∫ s, φ.1 s * g s)
  rw [eq,integral_sub (f := fun s => p s + q s - κ * p s) (g := fun s => t * r s)
      ((hp.add hq).sub (hp.const_mul κ)) (hr.const_mul t),
    integral_sub (f := fun s => p s + q s) (g := fun s => κ * p s) (hp.add hq) (hp.const_mul κ),
    integral_add hp hq,integral_const_mul,integral_const_mul]
  unfold p q r
  linarith only [hh]

end Tangential.NeumannGap

