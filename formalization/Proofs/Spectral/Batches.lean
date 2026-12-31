module
public import Proofs.Spectral.Cached

/-! Combining interval certificates for the integer test. -/
public section
namespace Tangential.Spectral
open Certificate

theorem every_spec {f : Nat → Bool} {n : Nat} :
    every f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · exact h.2
      exact h.1 i hl
    intro h
    exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h n (Nat.lt_succ_self _)⟩

theorem sumZ_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumZ f n = sumZ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumZ,sumZ,h n n.lt_succ_self,ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

namespace Plan
variable {p : Plan} {x : Rows} {m a b : Nat}

@[expose] def Ready (p : Plan) := ∀ i, i < p.n → p.check i = true

theorem ready_direct (h : p.tests 0 p.n = true) : p.Ready := by
  simpa only [Ready,tests,every_spec,Nat.zero_add] using h

theorem join (h : p.batch x a m = true) (k : p.batch x (a+m) b = true) :
    p.batch x a (m+b) = true := by
  simp only [batch,every_spec] at *
  intro i hi
  by_cases hl : i < m
  · exact h i hl
  rw [show a+i = a+m+(i-m) by omega]
  exact k _ (by omega)

theorem ready (h : p.batch x 0 p.n = true) : p.Ready := by
  simp only [batch,every_spec,Nat.zero_add,cached,Bool.and_eq_true,decide_eq_true_eq] at h
  intro i hi
  obtain ⟨⟨⟨he,hh⟩,hd⟩,hr⟩ := h i hi
  have hg : p.cachedGram x i = p.gram i := by
    apply sumZ_congr
    intro j hj
    rw [(h j hj).1.1.1,(h j hj).1.1.2]
  rw [cachedResidual,he,hg] at hr
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd,hr⟩

end Plan
end Tangential.Spectral
