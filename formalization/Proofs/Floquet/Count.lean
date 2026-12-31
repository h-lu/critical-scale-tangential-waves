module
public import Proofs.Floquet.Projection

/-! The dimension tests use complex linear combinations of the
representatives in the statement. They apply at repeated eigenvalues. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι] {T β a : ℝ} {U : Field} {d : ℕ}

lemma excess (hd : Fintype.card ι < d) (v : Fin d → ι → ℂ) :
    ∃ b : Fin d → ℂ, b ≠ 0 ∧ ∀ j, ∑ i, b i * v i j = 0 := by
  have hl : ¬ LinearIndependent ℂ v := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at hle
    exact hd.not_ge hle
  rw [Fintype.linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨b,hb,j,hj⟩ := hl
  exact ⟨b,fun he => hj (congrFun he j),fun i => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hb i⟩

lemma basis {E : Type} [AddCommGroup E] [Module ℂ E] {P : E → Prop} (h : Directions ℂ P d) :
    ∃ v : Fin d → E, (∀ j, P (v j)) ∧ ∀ b : Fin d → ℂ, b ≠ 0 → P (∑ j, b j • v j) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun j => ?_,hv⟩
  have hne : (fun k => if j = k then (1:ℂ) else 0) ≠ (0 : Fin d → ℂ) := by
    intro he
    simpa using congrFun he j
  simpa [ite_smul] using hv _ hne

lemma dirs {E : Type} [AddCommGroup E] [Module ℂ E] {P : E → Prop}
    (b : ι → E) (h : ∀ c : ι → ℂ, c ≠ 0 → P (∑ i, c i • b i)) :
    Directions ℂ P (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨fun j => b (e.symm j),fun c hc => ?_⟩
  have hne : c ∘ e ≠ 0 := fun he => hc (funext fun j => by simpa using congrFun he (e.symm j))
  have hh := h _ hne
  rw [← e.sum_comp (fun j => c j • b (e.symm j))]
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using hh

namespace Resolution
variable (r : Resolution T β U) {j : ι → ℕ}

lemma cancel (j : ι → ℕ) (hd : Fintype.card ι < d) (x : Fin d → Space T) :
    ∃ z : Fin d → ℂ, z ≠ 0 ∧ ∀ t, r.coef (∑ i, z i • x i) (j t) = 0 := by
  obtain ⟨z,hz,he⟩ := excess hd (fun i t => r.coef (x i) (j t))
  exact ⟨z,hz,fun t => by simpa only [coef,inner_sum,inner_smul_right] using he t⟩

lemma no_below (hj : ∀ i, r.l i < a → ∃ t, j t = i) (hd : Fintype.card ι < d) :
    ¬ Directions ℂ (twistBelow T β U a) d := by
  intro h
  obtain ⟨f,hf,hf'⟩ := Floquet.basis h
  choose x hx using fun i => represented r.k (hf i).1.l2
  obtain ⟨z,hz,he⟩ := r.cancel j hd x
  have hv := hf' z hz
  refine hv.2.2.not_ge (r.lower hv.1 (x:=∑ i, z i • x i) ?_ ?_)
  · rw [fst_sum]
    exact Rep.sum _ (fun i _ => (hx i).smul _)
  intro i hi
  obtain ⟨t,rfl⟩ := hj i hi
  exact he t

lemma count_below (hj : Function.Injective j) (hl : ∀ i, r.l (j i) < a)
    (hs : ∀ i, r.l i < a → ∃ t, j t = i) :
    Count ℂ (twistBelow T β U a) (Fintype.card ι) :=
  ⟨dirs (fun i => cjet (r.v (j i))) (fun _ => r.below_sum hj hl),
    r.no_below hs (Nat.lt_succ_self _)⟩

lemma vanishes {u : CField} {x : Space T} (h : TwistEquation T β U a u)
    (hx : Rep r.k x u) (ho : ∀ i, r.l i = a → r.coef x i = 0) : u = 0 := by
  have he : x = 0 := by
    apply r.coef_zero
    intro i
    by_cases hi : r.l i = a
    · exact ho i hi
    exact (r.mode i).1.orthogonal h r.pos r.matched hi (r.rep _) hx
  rw [he] at hx
  exact hx.vanish r.pos h.2.1 h.1.continuous

lemma count_mode (hj : Function.Injective j) (hl : ∀ i, r.l (j i) = a)
    (hs : ∀ i, r.l i = a → ∃ t, j t = i) :
    Count ℂ (TwistMode T β U a) (Fintype.card ι) := by
  constructor
  · apply dirs (fun i => r.v (j i))
    intro z hz
    constructor
    · apply TwistEquation.sum
      intro i _
      rw [← hl i]
      exact (r.mode _).1.smul _
    intro hh
    have he : Rep r.k (r.vecSum j Finset.univ z) (∑ i, z i • r.v (j i)) :=
      Rep.sum _ (fun i _ => (r.rep _).smul _)
    rw [hh] at he
    apply hz
    ext i
    have hi := r.coef_sum hj z (Finset.mem_univ i)
    rw [he.eq .zero,coef,inner_zero_right] at hi
    exact hi.symm
  intro h
  obtain ⟨f,hf,hf'⟩ := Floquet.basis h
  choose x hx using fun i => represented r.k (hf i).1.2.2.2.1
  obtain ⟨z,hz,he⟩ := r.cancel j (Nat.lt_succ_self _) x
  have hv := hf' z hz
  apply hv.2
  refine r.vanishes hv.1 (x:=∑ i, z i • x i) (Rep.sum _ (fun i _ => (hx i).smul _)) ?_
  intro i hi
  obtain ⟨t,rfl⟩ := hs i hi
  exact he t

lemma below_iff (n : ℕ) : Directions ℂ (twistBelow T β U a) (n+1) ↔ r.l n < a := by
  constructor
  · intro h
    by_contra! he
    refine r.no_below (j:=fun i : Fin n => i.val) ?_ (by simp) h
    intro i hi
    exact ⟨⟨i,lt_of_not_ge (fun h => hi.not_ge (he.trans (r.mono h)))⟩,rfl⟩
  exact fun h => ⟨fun i => cjet (r.v i.val),fun _ hn =>
    r.below_sum (j:=fun i : Fin (n+1) => i.val) Fin.val_injective
      (fun i => (r.mono (Nat.le_of_lt_succ i.isLt)).trans_lt h) hn⟩

end Resolution
end Tangential.Floquet
