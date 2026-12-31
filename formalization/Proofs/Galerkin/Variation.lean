module
public import Proofs.Galerkin.Maximum

/-! The first variation and the rank-one correction in the second variation.
Both are obtained at an unconstrained minimum of a polynomial. -/
public noncomputable section
namespace Tangential.Galerkin
open Set MeasureTheory Filter
open scoped Topology

lemma variations {m a b d p q : ℝ} (hm : 0 < m)
    (h : ∀ t : ℝ, (m+3*t*a+3*t^2*b+t^3*d)^2 ≤ m^2*(1+2*t*p+t^2*q)^3) :
    a = m*p ∧ 2*m*b ≤ m^2*q+a^2 := by
  let u : Line := fun t => 1+2*t*p+t^2*q
  let v : Line := fun t => m+3*t*a+3*t^2*b+t^3*d
  let f : Line := fun t => m^2*u t^3-v t^2
  let g : Line := fun t => m^2*(3*u t^2*(2*p+2*t*q))-2*v t*(3*a+6*t*b+3*t^2*d)
  have hu (t : ℝ) : HasDerivAt u (2*p+2*t*q) t := by
    convert ((((hasDerivAt_id' t).const_mul 2).mul_const p).const_add 1).add
      (((hasDerivAt_id' t).fun_pow 2).mul_const q) using 1
    norm_num
  have hv (t : ℝ) : HasDerivAt v (3*a+6*t*b+3*t^2*d) t := by
    have ht := hasDerivAt_id' t
    convert ((((ht.const_mul 3).mul_const a).const_add m).add
      (((ht.fun_pow 2).const_mul 3).mul_const b)).add ((ht.fun_pow 3).mul_const d) using 1
    norm_num; ring_nf; simp
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert (((hu t).fun_pow 3).const_mul (m^2)).sub ((hv t).fun_pow 2) using 1
    norm_num [g]
  have hmin : IsLocalMin f 0 := Eventually.of_forall fun t => by
    change f 0 ≤ f t
    rw [show f 0 = 0 by simp [f,u,v]]
    exact sub_nonneg.mpr (h t)
  have he := (hd 0).deriv.symm.trans hmin.deriv_eq_zero
  norm_num [g,u,v] at he
  have he' : a = m*p := by
    apply mul_left_cancel₀ hm.ne'
    linarith only [he]
  refine ⟨he',?_⟩
  have hg : HasDerivAt g (m^2*(24*p^2+6*q)-(18*a^2+12*m*b)) 0 := by
    have ht := hasDerivAt_id' (0:ℝ)
    convert (((((hu 0).fun_pow 2).const_mul 3).mul
      (((ht.const_mul 2).mul_const q).const_add (2*p))).const_mul (m^2)).sub
        (((hv 0).const_mul 2).mul ((((ht.const_mul 6).mul_const b).const_add (3*a)).add
          (((ht.fun_pow 2).const_mul 3).mul_const d))) using 1
    norm_num [u,v]; ring
  have h2 := OAI.DeGiorgi.second_deriv_nonneg_of_local_min (hd 0).continuousAt hmin
  rw [show deriv f = g from funext fun x => (hd x).deriv,hg.deriv,he'] at h2
  rw [he']
  linarith only [h2]

end Tangential.Galerkin

