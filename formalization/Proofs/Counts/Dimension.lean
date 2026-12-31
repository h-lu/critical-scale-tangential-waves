module
public import Proofs.Form.Pairing

/-! Dimension tests for fields and weak jets. In both instances coefficients
are real and linear combinations are taken on representatives. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set
variable {ι : Type*} [Fintype ι]
variable {t : Option ℝ} {U : Field} {a : ℝ}

theorem excess_coordinates (d : ℕ) (hd : Fintype.card ι < d)
    (v : Fin d → ι → ℝ) : ∃ b : Fin d → ℝ, b ≠ 0 ∧ ∀ j, ∑ i, b i * v i j = 0 := by
  have hl : ¬ LinearIndependent ℝ v := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at hle
    exact hd.not_ge hle
  rw [Fintype.linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨b,hb,j,hj⟩ := hl
  exact ⟨b,fun he => hj (congrFun he j),fun i => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hb i⟩

lemma pair_linear (b : ι → ℝ) {f : ι → Field} {g : Field}
    (hf : ∀ i, L2Cell t (f i)) (hg : L2Cell t g) :
    pair t (∑ i, b i • f i) g = ∑ i, b i * pair t (f i) g := by
  rw [pair_sum _ (fun i _ => (hf i).const_smul (b i)) hg]
  simp only [pair_smul]

lemma pair_linear_jet (b : ι → ℝ) {v : ι → Jet} {g : Field}
    (hv : ∀ i, CellForm t (v i)) (hg : L2Cell t g) :
    pair t (∑ i, b i • v i).1 g = ∑ i, b i * pair t (v i).1 g := by
  rw [fst_jet_sum]
  exact pair_linear _ (fun i => (hv i).l2) hg

lemma energy_linear (hU : Matched U) (b : ι → ℝ) {v : ι → Jet} {w : Jet}
    (hv : ∀ i, CellForm t (v i)) (hw : CellForm t w) :
    energy t U (∑ i, b i • v i) w = ∑ i, b i * energy t U (v i) w := by
  rw [energy_sum hU _ (fun i _ => (hv i).smul (b i)) hw]
  simp only [energy_smul]

lemma basis_test {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → Prop} {d : ℕ}
    (h : Directions ℝ P d) :
    ∃ v : Fin d → E, (∀ j, P (v j)) ∧ ∀ b : Fin d → ℝ, b ≠ 0 → P (∑ j, b j • v j) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun j => ?_,hv⟩
  have hne : (fun k => if j = k then (1:ℝ) else 0) ≠ (0 : Fin d → ℝ) := by
    intro he
    simpa using congrFun he j
  simpa [ite_smul] using hv _ hne

theorem at_most_below {b : ι → Field} (hb : ∀ i, L2Cell t (b i))
    (h : ∀ v, CellForm t v → (∀ j, pair t v.1 (b j) = 0) →
      a * cellMass t v ≤ cellQ t U v) :
    ¬ Directions ℝ (Below (CellForm t) (cellMass t) (cellQ t U) a) (Fintype.card ι + 1) := by
  intro hn
  obtain ⟨v,hv,hv'⟩ := basis_test hn
  obtain ⟨c,hc,he⟩ := excess_coordinates _ (Nat.lt_succ_self _)
    (fun i j => pair t (v i).1 (b j))
  have hk := hv' c hc
  refine hk.2.2.not_ge (h _ hk.1 fun j => ?_)
  rw [pair_linear_jet c (fun i => (hv i).1) (hb j)]
  exact he j

theorem at_most_kernel {b : ι → Field} (hb : ∀ i, L2Cell t (b i))
    (h : ∀ v, CellKernel t U v → (∀ j, pair t v (b j) = 0) → v = 0) :
    ¬ Directions ℝ (fun v => CellKernel t U v ∧ v ≠ 0) (Fintype.card ι + 1) := by
  intro hn
  obtain ⟨v,hv,hv'⟩ := basis_test hn
  obtain ⟨c,hc,he⟩ := excess_coordinates _ (Nat.lt_succ_self _)
    (fun i j => pair t (v i) (b j))
  have hk := hv' c hc
  refine hk.2 (h _ hk.1 fun j => ?_)
  rw [pair_linear c (fun i => (hv i).1.2.2.1) (hb j)]
  exact he j

end Tangential

