module
public import Proofs.GrowingCone.Peak

/-! Elementary two-dimensional orientation and the sign of a continuous nonzero determinant. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAngle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingCone Data

def area (x y : Pt) := x.1*y.2 - x.2*y.1

variable {u x y : Pt} {B : ℝ}

lemma multiple (hu : u ≠ 0) (he : area u x = 0) : ∃ b : ℝ, x = b • u := by
  unfold area at he
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h => hu (Prod.ext hx h)
    rw [hx,zero_mul,zero_sub,neg_eq_zero] at he
    refine ⟨x.2/u.2,Prod.ext ?_ (div_mul_cancel₀ _ hy).symm⟩
    change x.1 = x.2/u.2*u.1
    rw [hx,mul_zero]
    exact (mul_eq_zero.mp he).resolve_left hy
  refine ⟨x.1/u.1,Prod.ext (div_mul_cancel₀ _ hx).symm ?_⟩
  change x.2 = x.1/u.1*u.2
  field_simp
  linarith only [he]

lemma avoids (hx : 0 < B*area u x) (hy : 0 < B*area u y) : Avoids x y := by
  intro t ht he
  have h : (1-t)*(B*area u x)+t*(B*area u y) = B*area u ((1-t) • x+t • y) := by
    simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he,show area u 0 = 0 by simp [area],mul_zero] at h
  rcases ht.2.eq_or_lt with ht'|ht'
  · rw [ht'] at h; linarith
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hx)
    (mul_nonneg ht.1 hy.le)).ne h.symm

lemma fixed (hx : x ≠ 0) : Avoids x x := by
  intro t _ he
  rw [← add_smul,sub_add_cancel,one_smul] at he
  exact hx he

lemma positive {g : Line} (hc : Continuous g) (hn : ∀ t, g t ≠ 0)
    {z : ℝ} (hz : 0 < g z) (t : ℝ) : 0 < g t := by
  by_contra! ht
  obtain ⟨s,_,he⟩ := intermediate_value_uIcc (a:=t) (b:=z) hc.continuousOn
    (mem_uIcc_of_le ht hz.le)
  exact hn s he

end Tangential.GrowingAngle

