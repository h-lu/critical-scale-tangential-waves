module
public import Proofs.Iteration.Linear

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {a : ℝ} {u v : Field} {C : ℝ} {r : Space S}

def Out (S : Set Pt) (u : Field) (x : Pt) (f : Field) :=
  fderivWithin ℝ u (closure S) x (grad f x)

def Lower (S : Set Pt) (u : Field) :=
  ∀ x ∈ frontier S, ∃ f, Defines S x f ∧ Out S u x f < 0

def Upper (S : Set Pt) (u : Field) :=
  ∀ x ∈ frontier S, ∃ f, Defines S x f ∧ 0 < Out S u x f

def OrderedWall (S : Set Pt) (u v : Field) :=
  ∀ x ∈ frontier S, ∃ f, Defines S x f ∧ Out S u x f < Out S v x f

lemma Lower.order (hu : Lower S u) (hv : Neumann S v) : OrderedWall S u v := by
  intro x hx
  obtain ⟨f,hf,hs⟩ := hu x hx
  exact ⟨f,hf,lt_of_lt_of_eq hs (normal_zero hv hx hf).symm⟩

lemma Upper.order (hv : Upper S v) (hu : Neumann S u) : OrderedWall S u v := by
  intro x hx
  obtain ⟨f,hf,hs⟩ := hv x hx
  exact ⟨f,hf,lt_of_eq_of_lt (normal_zero hu hx hf) hs⟩

lemma compare (d : Domain S) (ha : 0 < a) (hu : Classical S u) (hv : Classical S v)
    (hw : OrderedWall S u v)
    (he : ∀ p ∈ S, -lap u p + a*u p ≤ -lap v p + a*v p + C) :
    ∀ p ∈ closure S, u p ≤ v p + C/a := by
  let w : Field := v + fun _ => C/a
  have hc : Classical S w := ⟨hv.1.add contDiffOn_const,hv.2.add contDiffOn_const⟩
  suffices ∀ p ∈ closure S, (u-w) p ≤ 0 by
    exact fun p hp => sub_nonpos.mp (this p hp)
  apply d.strict_max (classical_sub hu hc)
  · intro p hp hx
    have hv' := hv.2.contDiffAt (d.opened.mem_nhds hp)
    rw [lap_sub (hu.2.contDiffAt (d.opened.mem_nhds hp)) (hc.2.contDiffAt
      (d.opened.mem_nhds hp)),lap_add hv' contDiffAt_const,lap_const,Pi.zero_apply,add_zero]
    have hy : v p + C/a < u p := sub_pos.mp hx
    have ht := mul_lt_mul_of_pos_left hy ha
    rw [mul_add,mul_div_cancel₀ _ ha.ne'] at ht
    linarith only [ht,he p hp]
  intro p hp _
  obtain ⟨f,hf,hg⟩ := hw p hp
  refine ⟨f,hf,?_⟩
  have hd : HasFDerivWithinAt w (fderivWithin ℝ v (closure S) p) (closure S) p :=
    (hv.1.differentiableOn (by simp) p hp.1).hasFDerivWithinAt.add_const _
  have hh := (hu.1.differentiableOn (by simp) p hp.1).hasFDerivWithinAt.sub hd
  rw [hh.fderivWithin (d.unique _ hp.1),sub_apply]
  exact sub_neg.mpr hg

end Tangential.Wall.Iteration
