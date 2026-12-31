module
public import Proofs.GapForm.Project

/-! Adjoining the approximate kernel vector excludes the closed positive edge. -/
@[expose] public noncomputable section
namespace Tangential.GapForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {D : Jet → Prop} {m q p : Jet → ℝ} {φ v : Jet} {e γ : ℝ} {j : ℕ}


def atMost (D : Jet → Prop) (m q : Jet → ℝ) (a : ℝ) := fun v =>
  D v ∧ 0 < m v ∧ q v ≤ a*m v

namespace Test
variable (H : Test D m q p φ e)
include H

lemma adjoin (h : 4*e < γ) (hv : orth D p v) (hq : q v ≤ γ*m v)
    (t : ℝ) (ht : 0 < m v ∨ t ≠ 0) :
    Below D m q (2*γ) (v + t • φ) := by
  have hm := H.nonneg v hv.1
  have ht2 : 0 ≤ t^2*m φ := mul_nonneg (sq_nonneg _) H.pos.le
  have he : m (v+t • φ) = m v + t^2*m φ := by rw [H.mass v hv.1,hv.2,mul_zero,add_zero]
  have hl : 0 < m v + t^2*m φ := ht.elim (fun hp => add_pos_of_pos_of_nonneg hp ht2)
    (fun hn => add_pos_of_nonneg_of_pos hm (mul_pos (sq_pos_of_ne_zero hn) H.pos))
  refine ⟨H.domain v hv.1 _,he.symm ▸ hl,?_⟩
  rw [he]
  linarith only [H.energy v hv.1 t,hq,mul_lt_mul_of_pos_right h hl,
    mul_nonneg H.small hm,mul_nonneg H.small ht2,
    mul_nonneg (show 0 ≤ γ by linarith [H.small]) ht2]

lemma extend (h : 4*e < γ) (hd : Directions ℝ (atMost (orth D p) m q γ) j) :
    Directions ℝ (Below D m q (2*γ)) (j+1) := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨Fin.cons φ b,fun z hz => ?_⟩
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [add_comm]
  let a := fun i : Fin j => z i.succ
  by_cases ha : a = 0
  · have he (i : Fin j) : z i.succ = 0 := congrFun ha i
    have ht : z 0 ≠ 0 := by
      intro h0
      apply hz
      funext i
      exact Fin.cases h0 he i
    simp only [he,zero_smul,Finset.sum_const_zero]
    obtain ⟨h0,hm,hq,hp⟩ := H.zero
    exact H.adjoin h ⟨h0,hp⟩ (by rw [hm,hq,mul_zero]) _ (.inr ht)
  obtain ⟨hu,hm,hq⟩ := hb a ha
  exact H.adjoin h hu hq _ (.inl hm)

lemma compress (h : 4*e < γ) (hn : 1 ≤ n)
    (hl : Directions ℝ (Below D m q (-(2*γ))) (2*n-1))
    (hm : ¬ Directions ℝ (Below D m q (-γ)) (2*n))
    (hu : ¬ Directions ℝ (Below D m q (2*γ)) (2*n+1)) :
    CompressionGap D m q (fun v => p v = 0) n γ := by
  refine ⟨⟨H.project h hl,?_⟩,fun hd => hu (H.extend h hd)⟩
  rw [show 2*n-1+1 = 2*n by omega]
  rintro ⟨b,hb⟩
  exact hm ⟨b,fun z hz => ⟨(hb z hz).1.1,(hb z hz).2⟩⟩

end Test

end Tangential.GapForm
