module
public import Proofs.Inertia.Laws

/-! Combining strictly negative directions and null vectors in a strict positive-threshold count. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap

variable {K E : Type} [RCLike K] [AddCommGroup E] [Module K E]
  {D : E → Prop} {m q : E → ℝ} {a : ℝ} {n k : ℕ}

namespace Laws
variable (h : Laws K D m q)
include h

lemma combine (ha : 0 < a) (hn : Directions K (Below D m q 0) n)
    (hk : Directions K (kernel D m q) k) : Directions K (Below D m q a) (n+k) := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨w,hw⟩ := hk
  refine ⟨Fin.append v w,fun z hz => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  let y := fun i => z (Fin.castAdd k i)
  let x := fun i => z (Fin.natAdd n i)
  let u := ∑ i, y i • v i
  let t := ∑ i, x i • w i
  change Below D m q a (u+t)
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun he => hz (funext (Fin.addCases
      (fun i => congrFun hy i) (fun i => congrFun he i)))
    have ht := hw x hx
    have ht' := h.of_kernel ht
    rw [show u = 0 by simp [u,hy],zero_add]
    exact ⟨ht.1,ht.2.1,(h.null_zero ht').trans_lt (mul_pos ha ht.2.1)⟩
  have hu := hv y hy
  have ht : Null D q t := by
    by_cases hx : x = 0
    · rw [show t = 0 by simp [t,hx]]
      exact ⟨(h.zero hu.1).1,fun _ _ => by rw [add_zero]⟩
    exact h.of_kernel (hw x hx)
  have hD : D (u+t) := h.add hu.1 ht.1
  have hq : q (u+t) < 0 := by
    rw [ht.2 u hu.1]
    simpa only [zero_mul] using hu.2.2
  have hm := h.positive hD hq
  exact ⟨hD,hm,hq.trans (mul_pos ha hm)⟩

lemma one_one (ha : 0 < a) (hg : ¬ Directions K (Below D m q a) 3)
    (hn : Directions K (Below D m q 0) 1) (hk : Directions K (kernel D m q) 1) :
    Count K (Below D m q 0) 1 ∧ Count K (kernel D m q) 1 :=
  ⟨⟨hn,fun he => hg (h.combine ha he hk)⟩,⟨hk,fun he => hg (h.combine ha hn he)⟩⟩

lemma two_zero (ha : 0 < a) (hg : ¬ Directions K (Below D m q a) 3)
    (hn : Directions K (Below D m q 0) 2) :
    Count K (Below D m q 0) 2 ∧ Count K (kernel D m q) 0 := by
  have he := empty_dir K (kernel D m q)
  exact ⟨⟨hn,fun hx => hg (h.combine ha hx he)⟩,⟨he,fun hx => hg (h.combine ha hn hx)⟩⟩

end Laws

end Tangential.Inertia

