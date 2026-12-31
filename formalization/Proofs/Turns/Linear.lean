module
public import Proofs.Turns.Zeros

/-! Half-turn comparison along eigenspaces and under positive triangular changes of the data. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


lemma triangle {p : Pt} (hp : p ≠ 0) (ha : 0 < a) (b : ℝ) :
    Avoids p (a*p.1,a*p.2+b*p.1) := by
  intro t ht he
  have hh : 0 < 1-t+t*a := by
    rcases ht.1.eq_or_lt with hh|hh
    · rw [← hh]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hh ha)
  have hx : p.1 = 0 := by
    have hf := congrArg Prod.fst he
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_zero] at hf
    exact (mul_eq_zero.mp (show (1-t+t*a)*p.1 = 0 by linarith only [hf])).resolve_left hh.ne'
  apply hp
  refine Prod.ext hx ?_
  have hf := congrArg Prod.snd he
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_zero,hx,mul_zero,add_zero] at hf
  exact (mul_eq_zero.mp (show (1-t+t*a)*p.2 = 0 by linarith only [hf])).resolve_left hh.ne'

lemma triangular (hX : Loop L X) (ha : Continuous f) (hb : Continuous g)
    (hfa : Function.Periodic f L) (hgb : Function.Periodic g L) (hf : ∀ t, 0 < f t)
    (hY : Loop L Y) (he : ∀ t, Avoids (f t*(X t).1,f t*(X t).2+g t*(X t).1) (Y t)) :
    turns L X = turns L Y := by
  let Z : ℝ → Pt := fun t => (f t*(X t).1,f t*(X t).2+g t*(X t).1)
  have hh (t) : Avoids (X t) (Z t) := triangle (hX.nz t) (hf t) _
  have hz : Loop L Z := by
    refine ⟨(ha.mul hX.cont.fst).prodMk ((ha.mul hX.cont.snd).add (hb.mul hX.cont.fst)),
      fun t => ?_,fun t => ?_⟩
    · simp only [Z,hfa t,hgb t,hX.per t]
    simpa using hh t 1 (right_mem_Icc.mpr zero_le_one)
  exact (hX.equal hz hh).trans (hz.equal hY he)

lemma proportional (hX : Loop L X) (hY : Loop L Y)
    (he : ∀ t, ∀ r s : ℝ, r • X t + s • Y t = 0 → ∀ z, r • X z + s • Y z = 0) :
    turns L X = turns L Y := by
  by_cases ha : ∀ t, Avoids (X t) (Y t)
  · exact hX.equal hY ha
  unfold Avoids at ha
  push Not at ha
  obtain ⟨t,k,hk,h⟩ := ha
  have h₁ : k ≠ 0 := by
    rintro rfl
    exact hX.nz _ (by simpa using h)
  have h₂ : 1-k ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add] at h
    exact smul_ne_zero h₁ (hY.nz t) h
  refine hX.scale hY (div_ne_zero (neg_ne_zero.mpr h₂) h₁) (fun z => ?_)
  have hz := eq_neg_of_add_eq_zero_right (he t _ _ h z)
  rw [div_eq_inv_mul,mul_smul,neg_smul,← hz,inv_smul_smul₀ h₁]

end Tangential.Turns
