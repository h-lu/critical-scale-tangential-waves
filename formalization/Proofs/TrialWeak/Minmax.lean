module
public import Proofs.TrialWeak.Exterior

/-! One-based variational levels and cancellation of a single functional. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E] {D : E → Prop} {m q₀ : E → ℝ} {d : ℝ}

/-- A two-dimensional family is needed also to rule out an empty set
of upper thresholds in the definition by infimum. -/
def TwoTests (D : E → Prop) (m q₀ : E → ℝ) :=
  ∃ b c : E, ∃ t : ℝ, ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → Below D m q₀ t (x • b + y • c)

lemma two_coeff {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  exact hx (by funext i; fin_cases i <;> simp [h])

lemma TwoTests.test_one (h : TwoTests D m q₀) :
    ∃ t : ℝ, Directions ℝ (Below D m q₀ t) 1 := by
  obtain ⟨b,_,t,hb⟩ := h
  refine ⟨t,fun _ => b,fun x hx => ?_⟩
  have hm : x 0 ≠ 0 := fun he => hx (by funext i; fin_cases i; exact he)
  rw [Fin.sum_univ_one]
  simpa only [zero_smul,add_zero] using hb (x 0) 0 (.inl hm)

lemma TwoTests.test_two (h : TwoTests D m q₀) :
    ∃ t : ℝ, Directions ℝ (Below D m q₀ t) 2 := by
  obtain ⟨b,c,t,hb⟩ := h
  refine ⟨t,![b,c],fun x hx => ?_⟩
  rw [Fin.sum_univ_two]
  exact hb _ _ (two_coeff hx)

lemma first (hn : TwoTests D m q₀) (hb : ∀ v, D v → d*m v ≤ q₀ v) :
    d ≤ level D m q₀ 1 := by
  refine le_csInf hn.test_one ?_
  rintro t ⟨b,hb'⟩
  obtain ⟨hu,hp,ht⟩ := hb' 1 one_ne_zero
  exact ((mul_lt_mul_iff_left₀ hp).mp ((hb _ hu).trans_lt ht)).le

lemma cancel (l : E →ₗ[ℝ] ℝ) (b : Fin 2 → E) :
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ l (∑ i, x i • b i) = 0 := by
  by_cases h : l (b 0) = 0
  · exact ⟨![1,0],fun he => one_ne_zero (congrFun he 0),by simp [Fin.sum_univ_two,h]⟩
  refine ⟨![l (b 1),-l (b 0)],fun he => h (neg_eq_zero.mp (congrFun he 1)),?_⟩
  simp [Fin.sum_univ_two,mul_comm]

lemma second (hn : TwoTests D m q₀) (l : E →ₗ[ℝ] ℝ)
    (hb : ∀ v, D v → l v = 0 → d*m v ≤ q₀ v) :
    d ≤ level D m q₀ 2 := by
  refine le_csInf hn.test_two ?_
  rintro t ⟨b,hb'⟩
  obtain ⟨x,hx,he⟩ := cancel l b
  obtain ⟨hu,hp,ht⟩ := hb' x hx
  exact ((mul_lt_mul_iff_left₀ hp).mp ((hb _ hu he).trans_lt ht)).le

def valueMap : Jet →ₗ[ℝ] Field where
  toFun v := v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Rect
lemma Certified.level_bound {k : ℝ} {U : Field} {s : Finset ℕ} {r : ℕ → Idx} {a : Vec}
    (h : Certified k d U s r a)
    (hn : TwoTests (StripTest Trials.strip) (fun v => sqMass Trials.strip v.1) (q k U)) :
    d ≤ level (StripTest Trials.strip) (fun v => sqMass Trials.strip v.1) (q k U) 2 := by
  obtain ⟨l,hl⟩ := functional s r a
  refine second hn (l.comp valueMap) fun v hv he => h.bound hv ?_
  exact (hl _ hv.2.1.1).symm.trans he

end Tangential.TrialWeak
