module
public import Proofs.Boundary.Minimum

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u v : Field} {a : ℝ}

lemma Domain.maximum (h : Domain S) (hu : Classical S u) (hn : Neumann S u)
    (ha : 0 < a) (hi : ∀ x ∈ S, 0 < u x → a*u x ≤ lap u x) :
    ∀ x ∈ closure S, u x ≤ 0 := by
  obtain ⟨f,hf,_,hd⟩ := h.definer
  obtain ⟨c,hc⟩ := h.positive_shift ha hf.smooth
  let g := f + (fun _ => c)
  have hg : ContDiff ℝ ∞ g := hf.smooth.add contDiff_const
  have hle : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure S, (u - ε • g) x ≤ 0 := by
    intro ε hε
    have hsε : ContDiff ℝ ∞ (ε • g) := hg.const_smul ε
    apply h.strict_max (classical_sub hu
      (classical_of_smooth hsε.contDiffOn))
    · intro x hx hp
      have hs : ContDiffAt ℝ 2 u x := hu.2.contDiffAt (h.opened.mem_nhds hx)
      have he : lap g x = lap f x := by
        rw [lap_add (hf.smooth.of_le (by simp)).contDiffAt contDiffAt_const,lap_const,
          Pi.zero_apply,add_zero]
      rw [lap_sub hs (hsε.of_le (by simp)).contDiffAt,lap_smul,Pi.smul_apply,
        smul_eq_mul,he]
      have hb : ε * g x < u x := sub_pos.mp hp
      have ht := hi x hx ((mul_nonneg hε.le (hc x (subset_closure hx)).1).trans_lt hb)
      have hw : lap f x ≤ a * g x := (hc x (subset_closure hx)).2
      nlinarith only [mul_lt_mul_of_pos_left hb ha,mul_le_mul_of_nonneg_left hw hε.le,ht]
    intro x hx _
    refine ⟨f,hd x hx,?_⟩
    have he := (hu.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt.sub
      ((((hf.smooth.differentiable (by simp) x).hasFDerivAt.add_const c).const_smul ε).hasFDerivWithinAt)
    change HasFDerivWithinAt (u - ε • g) (fderivWithin ℝ u (closure S) x - ε • fderiv ℝ f x)
      (closure S) x at he
    have hi := defining_inward (hd x hx)
    rw [map_neg,neg_lt_zero] at hi
    rw [he.fderivWithin (h.unique _ hx.1),sub_apply,normal_zero hn hx (hd x hx),
      zero_sub,neg_lt_zero]
    exact mul_pos hε hi
  intro x hx
  have ht : Tendsto (fun ε : ℝ => u x - ε * g x) (𝓝[>] 0) (𝓝 (u x)) := by
    simpa using (tendsto_const_nhds (x:=u x)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const (g x))
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hε => hle _ hε x hx)

lemma Domain.neumann_sub (h : Domain S) (hu : Classical S u) (hv : Classical S v)
    (hn : Neumann S u) (hm : Neumann S v) : Neumann S (u-v) := by
  intro x hx f hf
  have he := (hu.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt.sub
    (hv.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt
  rw [he.fderivWithin (h.unique _ hx.1),sub_apply,hn _ hx f hf,hm _ hx f hf,
    sub_self]

lemma Domain.compare (h : Domain S) (hu : Classical S u) (hv : Classical S v)
    (hn : Neumann S u) (hm : Neumann S v)
    (ha : 0 < a) (hi : ∀ x ∈ S, v x < u x → a * (u x - v x) ≤ lap u x - lap v x) :
    ∀ x ∈ closure S, u x ≤ v x := by
  have he := h.maximum (classical_sub hu hv) (h.neumann_sub hu hv hn hm) ha
    (fun x hx hp => by
      rw [lap_sub (hu.2.contDiffAt (h.opened.mem_nhds hx)) (hv.2.contDiffAt (h.opened.mem_nhds hx))]
      exact hi x hx (sub_pos.mp hp))
  exact fun x hx => sub_nonpos.mp (he _ hx)

end Tangential.Wall
