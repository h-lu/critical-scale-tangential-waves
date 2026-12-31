module
public import Proofs.ReflectLevel.Base

/-! Trial directions obtained from the lowest Neumann modes and their reflected partners. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

structure Trial (b : Family g h u R) (n : ℕ) where
  v : Fin (n+1) → Double
  back : Fin (n+1) → graph g.Ω
  mem : ∀ i, g.reflectedD h R (v i)
  first : ∀ i, Rep (b.r.vec i.val) (v i).1
  second : ∀ i, Rep (back i) (v i).2

theorem Family.trial (b : Family g h u R) (n : ℕ) : Nonempty (Trial b n) := by
  choose f hm hr using b.r.mode
  let v := fun i : Fin (n+1) => ReflectLift.lift g h R (jet (f i.val))
  have hd (i : Fin (n+1)) : g.reflectedD h R (v i) :=
    lifted b.tube (hr i.val).form ((hm i.val).1.1.mono subset_closure)
  choose y hy using fun i => encode (hd i).2.1
  exact ⟨v,y,hd,fun i => hr i.val,hy⟩

namespace Trial
variable {b : Family g h u R} (t : Trial b n)
abbrev Coeff (n : ℕ) := Fin (n+1) → ℝ

def sum (z : Coeff n) : Double := ∑ i, z i • t.v i

lemma domain (z : Coeff n) : g.reflectedD h R (t.sum z) :=
  b.tube.sum _ _ fun i _ => Reflection.smul (t.mem i) _

lemma head (z : Coeff n) :
    Rep (b.r.combine Fin.val Finset.univ z) (t.sum z).1 := by
  simp only [sum,Prod.fst_sum,Prod.smul_fst]
  exact Rep.sum _ fun i _ => (t.first i).smul _

lemma tail (z : Coeff n) :
    Rep (∑ i, z i • t.back i) (t.sum z).2 := by
  simp only [sum,Prod.snd_sum,Prod.smul_snd]
  exact Rep.sum _ fun i _ => (t.second i).smul _

lemma square (z : Coeff n) : g.mass (t.sum z).1 = ∑ i, z i ^ 2 :=
  (t.head z).mass.symm.trans (b.r.square Fin.val_injective _ _)

lemma positive {z : Coeff n} (hz : z ≠ 0) : 0 < g.mass (t.sum z).1 :=
  (b.r.positive Fin.val_injective hz).trans_eq (t.head z).mass

lemma leading (z : Coeff n) :
    b.energy (t.sum z).1 ≤ (b.r.l n + b.shift) * g.mass (t.sum z).1 := by
  have he : b.energy (t.sum z).1 =
      ∑ i, (b.r.l i.val + b.shift)*z i ^ 2 :=
    (b.S.diagonal (t.head z)).symm.trans (b.r.energy Fin.val_injective _ _)
  rw [he,t.square,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (add_le_add_left (b.r.mono (Nat.le_of_lt_succ i.isLt)) _) (sq_nonneg _)

end Trial

end Tangential.ReflectLevel
