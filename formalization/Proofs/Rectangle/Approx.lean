module
public import Proofs.Rectangle.Green

/-! Density of real product cosines on the closed square. The proof
uses the real Stone-Weierstrass theorem and the two coordinate cosines. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Real Set
variable {f g : Field}

inductive Span : Field → Prop where
  | mode (a : Idx) : Span (e a)
  | add {u v : Field} : Span u → Span v → Span (u+v)
  | smul (t : ℝ) {u : Field} : Span u → Span (t • u)

namespace Span

lemma constant (a : ℝ) : Span (fun _ => a) := by
  have he : (fun _ : Pt => a) = a • e (0,0) := by ext; simp [e,C]
  rw [he]
  exact smul _ (mode _)

lemma continuous (h : Span f) : Continuous f := by
  induction h with
  | mode a => exact cont a
  | add _ _ hf hg => exact hf.add hg
  | smul a _ hf => exact hf.const_smul a

lemma mode_mul (a : Idx) (h : Span f) : Span (e a * f) := by
  induction h with
  | mode b =>
    rw [e_mul]
    exact smul _ (add (add (add (mode _) (mode _)) (mode _)) (mode _))
  | add _ _ hf hg => rw [mul_add]; exact hf.add hg
  | smul t _ hf => rw [mul_smul_comm]; exact smul _ hf

lemma mul (hf : Span f) (hg : Span g) : Span (f*g) := by
  induction hf with
  | mode a => exact mode_mul a hg
  | add _ _ hu hv => rw [add_mul]; exact hu.add hv
  | smul t _ hu => rw [smul_mul_assoc]; exact smul _ hu

lemma finite (h : Span f) :
    ∃ s : Finset Idx, ∀ g : Field, Continuous g → (∀ i ∈ s, M (e i) g = 0) → M f g = 0 := by
  induction h with
  | mode i => exact ⟨{i},fun _ _ hg => hg _ (by simp)⟩
  | add hu hv ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s ∪ t,fun g hg h => ?_⟩
    rw [M_add hu.continuous hv.continuous hg,hs g hg (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht g hg (fun i hi => h i (Finset.mem_union_right _ hi)),zero_add]
  | smul a _ ha =>
    obtain ⟨s,hs⟩ := ha
    refine ⟨s,fun g hg h => ?_⟩
    rw [M_smul,hs g hg h,mul_zero]

end Span

def alg : Subalgebra ℝ C(↥sqr,ℝ) where
  carrier := {u | ∃ f, Span f ∧ ∀ x : ↥sqr, u x = f x}
  algebraMap_mem' a := ⟨_,Span.constant a,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,he⟩ ⟨g,hg,hg'⟩
    exact ⟨_,hf.add hg,fun x => congrArg₂ (· + ·) (he x) (hg' x)⟩
  mul_mem' := by
    rintro u v ⟨f,hf,he⟩ ⟨g,hg,hg'⟩
    exact ⟨_,hf.mul hg,fun x => congrArg₂ (· * ·) (he x) (hg' x)⟩

lemma separates : alg.SeparatesPoints := by
  intro x y hn
  by_contra! h
  have ha (a : Idx) : e a x = e a y := by
    let u : C(↥sqr,ℝ) := ⟨fun z => e a z,(cont a).comp continuous_subtype_val⟩
    have hu : u ∈ alg := ⟨_,Span.mode a,fun _ => rfl⟩
    exact h u ⟨u,hu,rfl⟩
  have hi {a b : ℝ} (ha : a ∈ seg) (hb : b ∈ seg) (he : cos (π*a) = cos (π*b)) : a=b := by
    have hm (x : ℝ) (hx : x ∈ seg) : π*x ∈ Icc 0 π :=
      ⟨mul_nonneg pi_pos.le hx.1,mul_le_of_le_one_right pi_pos.le hx.2⟩
    exact mul_left_cancel₀ pi_pos.ne' (injOn_cos (hm _ ha) (hm _ hb) he)
  exact hn (Subtype.ext (Prod.ext
    (hi x.property.1 y.property.1 (by simpa [e,C] using ha (1,0)))
    (hi x.property.2 y.property.2 (by simpa [e,C] using ha (0,1)))))

lemma approximate (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Span g ∧ M (f-g) (f-g) ≤ ε^2 := by
  let _ : CompactSpace (↥sqr) := isCompact_iff_compactSpace.mp compact
  obtain ⟨u,hu⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    alg separates (fun x : ↥sqr => f x) (hf.comp continuous_subtype_val) ε hε
  obtain ⟨g,hg,he⟩ := u.property
  refine ⟨g,hg,?_⟩
  have hc := hf.sub hg.continuous
  rw [M,← J_const (ε^2)]
  refine J_le (hc.mul hc) continuous_const fun x hx => ?_
  have hh := hu ⟨x,hx⟩
  rw [he,Real.norm_eq_abs,abs_sub_comm] at hh
  rw [Pi.mul_apply,Pi.sub_apply,← sq]
  exact sq_le_sq.mpr (hh.le.trans (le_abs_self _))

end Tangential.Rect
