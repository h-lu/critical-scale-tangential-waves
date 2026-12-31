module
public import Proofs.Wall.Graph

/-! Exact R2 jets and their classes modulo equality almost everywhere. -/
@[expose] public noncomputable section
namespace Tangential.Wall
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {S : Set Pt} {u v : graph S} {f g : Jet}

structure Rep (u : graph S) (f : Jet) : Prop where
  val : ⇑(J S u) =ᵐ[μ S] f.1
  x : ⇑(X S u) =ᵐ[μ S] f.2.1
  y : ⇑(Y S u) =ᵐ[μ S] f.2.2

def rep (u : graph S) : Jet := (J S u,X S u,Y S u)
lemma represents (u : graph S) : Rep u (rep u) :=
  ⟨EventuallyEq.rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩

lemma Rep.form (h : Rep u f) : HOne S f :=
  (mem_iff (t:=u.val) h.val h.x h.y).mp u.property

lemma encode (h : HOne S f) : ∃ u : graph S, Rep u f := by
  let t : Triple S := WithLp.toLp 2 ((h.2.1.toLp _),WithLp.toLp 2
    (h.2.2.1.toLp _,h.2.2.2.toLp _))
  have ht : t ∈ graph S :=
    (mem_iff (w:=f) (t:=t) h.2.1.coeFn_toLp h.2.2.1.coeFn_toLp h.2.2.2.coeFn_toLp).mpr h
  exact ⟨⟨t,ht⟩,h.2.1.coeFn_toLp,h.2.2.1.coeFn_toLp,h.2.2.2.coeFn_toLp⟩

lemma ext (h : J S u = J S v) (hx : X S u = X S v) (hy : Y S u = Y S v) : u = v :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h
    (WithLp.ofLp_injective 2 (Prod.ext hx hy))))

lemma Rep.unique (h : Rep u f) (k : Rep v f) : u = v :=
  ext (Lp.ext (h.val.trans k.val.symm)) (Lp.ext (h.x.trans k.x.symm)) (Lp.ext (h.y.trans k.y.symm))

lemma Rep.mass (h : Rep u f) : ‖J S u‖^2 = sqMass S f.1 := sq_eq h.val
lemma Rep.norm (h : Rep u f) :
    ‖u‖^2 = sqMass S f.1 + (sqMass S f.2.1 + sqMass S f.2.2) := by
  rw [graph_norm,h.mass,sq_eq h.x,sq_eq h.y]

lemma Rep.add (h : Rep u f) (k : Rep v g) : Rep (u+v) (f+g) := by
  constructor <;> rw [map_add]
  · exact (Lp.coeFn_add ..).trans (h.val.add k.val)
  · exact (Lp.coeFn_add ..).trans (h.x.add k.x)
  · exact (Lp.coeFn_add ..).trans (h.y.add k.y)

lemma Rep.smul (h : Rep u f) (a : ℝ) : Rep (a • u) (a • f) := by
  constructor <;> rw [map_smul]
  · exact (Lp.coeFn_smul ..).trans (h.val.mono fun _ e => congrArg (a * ·) e)
  · exact (Lp.coeFn_smul ..).trans (h.x.mono fun _ e => congrArg (a * ·) e)
  · exact (Lp.coeFn_smul ..).trans (h.y.mono fun _ e => congrArg (a * ·) e)

lemma Rep.sum {ι : Type*} {u : ι → graph S} {f : ι → Jet}
    (s : Finset ι) (h : ∀ i ∈ s, Rep (u i) (f i)) : Rep (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor <;> rw [map_zero] <;> exact Lp.coeFn_zero ..
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma form_add (h : HOne S f) (k : HOne S g) : HOne S (f+g) := by
  obtain ⟨_,hf⟩ := encode h
  obtain ⟨_,hg⟩ := encode k
  exact (hf.add hg).form

lemma form_smul (h : HOne S f) (a : ℝ) : HOne S (a • f) := by
  obtain ⟨_,hf⟩ := encode h
  exact (hf.smul a).form

end Tangential.Wall
