module
public import Proofs.NeumannGap.Regular

/-! A classical obstruction to coercivity on the constrained weak half-line domain. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

structure Obstruction (U k f : Line) (l a : ℝ) : Prop where
  reg : Regular f
  ne : f ≠ 0
  le : l ≤ 0
  mult : 0 ≤ a
  orth : (∫ s in ray, k s * f s) = 0
  ode : ∀ s, deriv (deriv f) s = (U s-l)*f s - a*k s

variable {A : LineForm.Weight} {d l a : ℝ} {U k f : Line}

lemma orient (hr : Regular f) (hn : f ≠ 0) (hl : l ≤ 0)
    (ho : (∫ s in ray, k s * f s) = 0)
    (he : ∀ s, deriv (deriv f) s = (U s-l)*f s - a*k s) :
    ∃ v b, Obstruction U k v l b := by
  rcases le_total 0 a with ha|ha
  · exact ⟨f,a,hr,hn,hl,ha,ho,he⟩
  refine ⟨-f,-a,hr.neg,neg_ne_zero.mpr hn,hl,neg_nonneg.mpr ha,?_,fun s => ?_⟩
  · simp only [Pi.neg_apply,mul_neg,integral_neg,ho,neg_zero]
  rw [show deriv (-f) = -deriv f from funext fun t => (hr.diff t).hasDerivAt.neg.deriv,
    (hr.d2 s).hasDerivAt.neg.deriv,he,Pi.neg_apply]
  ring

theorem Shift.coercive (hs : Shift U A d) (hk : Regular k)
    (hex : ∀ f l a, Obstruction U k f l a → False) :
    ∃ b : ℝ, 0 < b ∧ ∀ u, LineDomain ray u → (∫ s in ray, k s * u.1 s) = 0 →
      b * lineMass ray u ≤ lineQ ray U u := by
  have hm : MemLp k 2 := hk.size.mass
  apply hs.descend hm hk.even
  by_contra hn
  obtain ⟨κ,u,t,hκ,hc,hj,he⟩ := failure (compact hs.lower) hn
  obtain ⟨hr,ho,hd⟩ := euler hs.square_even hm.coeFn_toLp hk.smooth.continuous hk.even hc.1 he
  have hu := regular_rep hs hc.1 hr hd
  have hz : rep u ≠ 0 := by
    intro hz
    apply hj
    apply Lp.ext
    have hx := rep_ae u
    rw [hz] at hx
    exact hx.trans (Lp.coeFn_zero _ _ _).symm
  have hi : (∫ s in ray, k s * rep u s) = 0 := by
    have hh := hc.2
    have hj : Integrable (fun s => k s * rep u s) := hm.integrable_mul hu.size.mass
    rw [inner_ae hm.coeFn_toLp (rep_ae u),Rank.even_integral hj
      (by intro s; rw [hk.even,hu.even])] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have hh (s) : deriv (deriv (rep u)) s = (U s-(κ-d))*rep u s - t*k s := by
    rw [ho,rhs,hs.square]
    ring
  obtain ⟨v,b,hv⟩ := orient hu hz (sub_nonpos.mpr hκ) hi hh
  exact hex _ _ _ hv

end Tangential.NeumannGap

