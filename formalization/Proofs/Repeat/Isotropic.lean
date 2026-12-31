module
public import Proofs.Repeat.Dual

/-! Null jets independent modulo the weak kernel yield genuine
negative directions. The corrected dual family has Gram matrix
minus twice the identity. -/
public noncomputable section
namespace Tangential.Repeat
open Set MeasureTheory
variable {t : Option ℝ} {U W : Field} {d : ℕ}

lemma isotropic (hu : Matched U) (ha : Allowed t W) {v : Fin d → Jet}
    (hv : ∀ i, CellForm t (v i)) (ho : ∀ i j, energy t U (v i) (v j) = 0)
    (hn : ∀ a : Fin d → ℝ, (∀ w, CellForm t w →
      energy t U (∑ i, a i • v i) w = 0) → a = 0) :
    Directions ℝ (Negative t U) d := by
  obtain ⟨u,hh,he⟩ := dual_vectors hu ha hv hn
  let A (i j : Fin d) := energy t U (u i) (u j) / 2 + if i = j then 1 else 0
  let w (i : Fin d) := ∑ j, A i j • v j
  have hw (i) : CellForm t (w i) := CellForm.sum ha _ (fun j _ => (hv j).smul _)
  have hz (i j) : energy t U (w i) (v j) = 0 := by
    unfold w
    rw [energy_linear hu _ hv (hv j)]
    simp [ho]
  have h0 (i j) : energy t U (w i) (w j) = 0 := by
    rw [show energy t U (w i) (w j) = _ from energy_linear hu (A i) hv (hw j)]
    simp_rw [energy_comm _ _ _ (w j),hz]
    simp
  have ht (i j) : energy t U (w i) (u j) = A i j := by
    rw [show energy t U (w i) (u j) = _ from energy_linear hu (A i) hv (hh j)]
    simp [he]
  apply negative_gram (w:=fun i => u i - w i) hu ha (fun i => (hh i).sub (hw i))
  intro i j
  rw [energy_sub hu (hh i) (hw i) ((hh j).sub (hw j)),energy_comm _ _ (u i),
    energy_sub hu (hh j) (hw j) (hh i),energy_comm _ _ (w i),
    energy_sub hu (hh j) (hw j) (hw i),energy_comm _ _ (u j) (w i),ht,ht,h0,
    energy_comm _ _ (u j) (u i)]
  unfold A
  rw [energy_comm _ _ (u j) (u i)]
  by_cases heq : i = j
  · subst j; simp only [ite_true]; ring
  simp only [heq,Ne.symm heq,ite_false]
  ring

end Tangential.Repeat
