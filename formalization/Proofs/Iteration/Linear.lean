module
public import Proofs.Iteration.Shift

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {a : ℝ} (ha : 1 ≤ a) (d : Domain S)
  {f : Field} {r : Space S}

lemma solve_smooth (hf : ContDiffOn ℝ ∞ f (closure S))
    (hr : r = restrict hf.continuousOn) :
    ∃ u : Field, ∃ hu : ContDiffOn ℝ ∞ u (closure S), Neumann S u ∧
      (∀ p ∈ S, -lap u p + a*u p = f p) ∧ solve ha d r = restrict hu.continuousOn := by
  let v := lift S ha (d.includeMass r)
  have he : ⇑(d.includeMass r - a • J S v) =ᵐ[μ S] f + (fun _ => -a) * ⇑(J S v) := by
    have h₁ : ⇑(d.includeMass r) =ᵐ[μ S] f := by rw [hr];exact d.ae_restrict _
    apply (Lp.coeFn_sub ..).trans
    filter_upwards [h₁,Lp.coeFn_smul a (J S v)] with p hp hq
    simp only [hp,hq,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      neg_mul,sub_eq_add_neg]
  obtain ⟨u,hu,hs,hn,hp⟩ := d.linear (lift_poisson ha (d.includeMass r)) hf contDiffOn_const he
  refine ⟨u,hs,hn,fun p hh => ?_,d.injective ?_⟩
  · rw [hp p hh];ring
  rw [include_solve]
  exact Lp.ext (hu.val.trans (d.ae_restrict _).symm)

include d in
lemma bound (ha : 1 ≤ a) {u : Field} (hu : Classical S u) (hn : Neumann S u)
    {C : ℝ} (he : ∀ p ∈ S, -lap u p + a * u p ≤ C) :
    ∀ p ∈ closure S, u p ≤ C/a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hc : Classical S (fun _ => C/a) := ⟨contDiffOn_const,contDiffOn_const⟩
  have hh : Neumann S (fun _ => C/a) := by
    intro p _ _ _
    rw [fderivWithin_const_apply,zero_apply]
  apply d.compare hu hc hn hh hp
  intro x hx _
  rw [lap_const,Pi.zero_apply,mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [he x hx]

lemma closed_smooth [CompactSpace (↥(closure S))] {P : Space S → Prop}
    (hp : IsClosed {r | P r})
    (h : ∀ f : Field, ∀ hf : ContDiff ℝ ∞ f, P (restrict hf.continuous.continuousOn))
    (r : Space S) : P r := by
  refine closure_minimal ?_ hp (smooth_dense r)
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

lemma norm_solve [CompactSpace (↥(closure S))] (r : Space S) :
    ‖solve ha d r‖ ≤ ‖r‖/a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  apply closed_smooth (P:=fun r => ‖solve ha d r‖ ≤ ‖r‖/a)
    (isClosed_le (solve ha d).continuous.norm (continuous_norm.div_const _))
  intro f hf
  let q : Space S := restrict hf.continuous.continuousOn
  have hb (p : Pt) (hx : p ∈ S) : |f p| ≤ ‖q‖ := q.norm_coe_le_norm ⟨p,subset_closure hx⟩
  obtain ⟨u,hu,hn,he,hr⟩ := solve_smooth ha d hf.contDiffOn (r:=q) rfl
  have h₁ := bound d ha (classical_of_smooth hu) hn (C:=‖q‖)
    (fun p hx => (he p hx).le.trans (le_abs_self _ |>.trans (hb p hx)))
  have h₂ : Neumann S (-u) := by
    intro p hx g hg
    rw [((hu.differentiableOn (by simp) p hx.1).hasFDerivWithinAt.neg).fderivWithin
      (d.unique _ hx.1),neg_apply,hn _ hx g hg,neg_zero]
  have h₃ := bound d ha (u:=-u) (classical_of_smooth hu.neg) h₂ (C:=‖q‖) (fun p hx => by
    rw [lap_neg,Pi.neg_apply,Pi.neg_apply]
    linarith only [(abs_le.mp (hb p hx)).1,he p hx])
  change ‖solve ha d q‖ ≤ ‖q‖/a
  rw [hr]
  apply (ContinuousMap.norm_le _ (show 0 ≤ ‖q‖/a by positivity)).mpr
  intro p
  exact abs_le.mpr ⟨neg_le.mp (h₃ _ p.2),h₁ _ p.2⟩

end Tangential.Wall.Iteration
