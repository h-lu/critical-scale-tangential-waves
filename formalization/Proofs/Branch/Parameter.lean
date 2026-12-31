module
public import Proofs.Branch.Detuning

/-! Inversion in the squared amplitude, including the one-sided
selection of the positive amplitude at the threshold. -/
@[expose] public noncomputable section
namespace Tangential
open Filter
open scoped Topology

theorem analytic_line_inverse {F : Line} {x y m : ℝ} (ha : AnalyticAt ℝ F x)
    (hd : HasDerivAt F m x) (hv : F x = y) (hm : m ≠ 0) :
    ∃ G : Line, AnalyticAt ℝ G y ∧ G y = x ∧ HasDerivAt G m⁻¹ y ∧
      (∀ᶠ t in 𝓝 y, F (G t) = t) ∧ (∀ᶠ t in 𝓝 x, G (F t) = t) := by
  subst y
  rw [← hd.deriv] at hm ⊢
  have h := ha.hasStrictDerivAt
  exact ⟨_,ha.analyticAt_localInverse hm,(h.eventually_left_inverse hm).self_of_nhds,
    (h.to_localInverse hm).hasDerivAt,h.eventually_right_inverse hm,h.eventually_left_inverse hm⟩

namespace Galerkin.Frame
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}

structure Parameter (c : Cells) (d : Line) (γ : ℝ) (β : Line) : Prop where
  analytic : AnalyticAt ℝ β c.kStar
  zero : β c.kStar = 0
  slope : HasDerivAt β (-(2*c.kStar)/γ) c.kStar
  eqn : ∀ᶠ k in 𝓝 c.kStar, k^2 = c.a+β k*d (β k)
  unique : ∀ᶠ u in 𝓝 (0:ℝ), ∀ k : ℝ, k^2 = c.a+u*d u → β k = u

variable (h : b.Law g d γ)
include h

theorem Law.parameter : ∃ β, Parameter c d γ β := by
  let F : Line := fun x => c.a+x*d x
  have ha : AnalyticAt ℝ F 0 := analyticAt_const.add (analyticAt_id.mul h.analytic)
  have hd : HasDerivAt F (-γ) 0 := by
    simpa [F,h.value] using! ((hasDerivAt_id' (0:ℝ)).fun_mul
      h.analytic.differentiableAt.hasDerivAt).const_add c.a
  obtain ⟨G,hG,hz,hd',hr,hl⟩ := analytic_line_inverse ha hd (show F 0 = c.a by simp [F])
    (neg_ne_zero.mpr h.pos.ne')
  have hu : HasDerivAt (fun k : ℝ => k^2) (2*c.kStar) c.kStar := by
    simpa using! (hasDerivAt_id' c.kStar).pow 2
  have hs := b.lines.kStar_sq
  have ht := hu.continuousAt.tendsto
  rw [hs] at ht
  refine ⟨fun k => G (k^2),?_,by rw [hs,hz],?_,?_,?_⟩
  · exact (show AnalyticAt ℝ G (c.kStar^2) by rwa [hs]).comp (f:=fun k : ℝ => k^2)
      (show AnalyticAt ℝ (fun k : ℝ => k^2) c.kStar by fun_prop)
  · have hd'' : HasDerivAt G (-γ)⁻¹ (c.kStar^2) := hs.symm ▸ hd'
    convert hd''.comp (h:=fun k : ℝ => k^2) c.kStar hu using 1 <;> try rfl
    ring
  · filter_upwards [ht.eventually hr] with k hk
    exact hk.symm
  · filter_upwards [hl] with u hu k hk
    rw [hk]
    exact hu

lemma Law.negative : ∀ᶠ t in 𝓝 (0:ℝ), d t < 0 :=
  h.analytic.continuousAt.eventually (gt_mem_nhds (by rw [h.value]; exact neg_neg_of_pos h.pos))

lemma Law.sign (hb : Parameter c d γ β) :
    ∀ᶠ k in 𝓝 c.kStar, 0 < k ∧ (0 < β k ↔ k < c.kStar) := by
  have ht := hb.analytic.continuousAt.tendsto
  rw [hb.zero] at ht
  filter_upwards [hb.eqn,ht.eventually h.negative,lt_mem_nhds b.lines.kStar_pos] with k he hn hk
  have hp := b.lines.kStar_pos
  have hs := b.lines.kStar_sq
  refine ⟨hk,⟨fun hu => ?_,fun hu => ?_⟩⟩
  · have hh := mul_neg_of_pos_of_neg hu hn
    nlinarith
  · by_contra! hu'
    have hh := mul_nonneg_of_nonpos_of_nonpos hu' hn.le
    nlinarith

lemma Law.remainder : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0:ℝ),
    |a^2*d (a^2)+γ*a^2| ≤ C*a^4 := by
  obtain ⟨r,hr,he⟩ := analytic_first h.analytic
  let C := |r 0|+1
  have hc : |r 0| < C := lt_add_one _
  have ht : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.pow 2 : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 (0^2)))
  refine ⟨C,(abs_nonneg _).trans_lt hc,?_⟩
  filter_upwards [ht.eventually he,ht.eventually (hr.continuousAt.abs.eventually
    (gt_mem_nhds hc))] with x hx hu
  rw [hx,h.value,smul_eq_mul,show x^2*(-γ+x^2*r (x^2))+γ*x^2 = r (x^2)*x^4 by ring,
    abs_mul,abs_of_nonneg (show 0 ≤ x^4 by positivity)]
  exact mul_le_mul_of_nonneg_right hu.le (by positivity)

omit h in
lemma Parameter.sqrt_tendsto (hb : Parameter c d γ β) :
    Tendsto (fun k => Real.sqrt (β k)) (𝓝 c.kStar) (𝓝 0) := by
  simpa [hb.zero] using hb.analytic.continuousAt.sqrt.tendsto

end Galerkin.Frame
end Tangential
