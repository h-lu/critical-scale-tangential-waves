module
public import Proofs.Floquet.Count

/-! Identification with the one-based variational levels, including
both dimension statements at every real threshold. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
variable {T β : ℝ} {U W : Field} {c : Cells}

namespace Resolution
variable (r : Resolution T β U)

lemma level (n : ℕ) : twistLevel T β U (n+1) = r.l n := by
  have he : {a | Directions ℂ (twistBelow T β U a) (n+1)} = Ioi (r.l n) :=
    Set.ext fun _ => r.below_iff n
  rw [twistLevel,he,csInf_Ioi]

lemma finite_le (a : ℝ) : {i | r.l i ≤ a}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (r.top.eventually (eventually_gt_atTop a))
  exact (finite_Iio N).subset fun i hi =>
    lt_of_not_ge fun h => (hN i h).not_ge hi

lemma exactly (p : ℝ → Prop) (h : {i | p (r.l i)}.Finite) :
    Exactly {i | 1 ≤ i ∧ p (twistLevel T β U i)} {i | p (r.l i)}.ncard := by
  have he : {i | 1 ≤ i ∧ p (twistLevel T β U i)} = Nat.succ '' {i | p (r.l i)} := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [r.level]
  rw [he]
  exact ⟨h.image _,ncard_image_of_injective _ Nat.succ_injective⟩

include r in
theorem spectrum : TwistSpectrum T β U := by
  have ht : Tendsto (twistLevel T β U) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [r.level]
    exact r.top
  refine ⟨?_,ht,?_,fun a => ?_⟩
  · rintro (_|i) hi (_|j) hj hij
    · simp at hi
    · simp at hi
    · simp at hj
    rw [r.level,r.level]
    exact r.mono (Nat.le_of_succ_le_succ hij)
  · rintro (_|i) hi
    · omega
    rw [r.level]
    exact ⟨_,r.mode i⟩
  let D := {i | r.l i < a}
  let N := {i | r.l i = a}
  have hd : D.Finite := (r.finite_le a).subset fun i (h : r.l i < a) => h.le
  have hn : N.Finite := (r.finite_le a).subset fun i (h : r.l i = a) => h.le
  let := hd.fintype
  let := hn.fintype
  refine ⟨⟨D.ncard,r.exactly (· < a) hd,?_⟩,N.ncard,r.exactly (· = a) hn,?_⟩
  · rw [← fintypeCard_eq_ncard]
    exact r.count_below (j:=fun i : D => i.val) Subtype.val_injective (fun i => i.property)
      (fun i h => ⟨⟨i,h⟩,rfl⟩)
  rw [← fintypeCard_eq_ncard]
  exact r.count_mode (j:=fun i : N => i.val) Subtype.val_injective (fun i => i.property)
    (fun i h => ⟨⟨i,h⟩,rfl⟩)

end Resolution

theorem spectrum (hc : c.Lines) (hw : PositiveCell c.upper W) (ht : 0 < T) (hp : Period W T)
    (β : ℝ) : TwistSpectrum T β (c.U W) := by
  obtain ⟨r⟩ := resolution hc hw ht hp β
  exact r.spectrum

end Tangential.Floquet
