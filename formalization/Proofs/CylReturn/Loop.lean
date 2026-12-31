module
public import Proofs.CylReturn.Primitive

/-! Return estimates for paired distributional projections on a circle with signed twist. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


def Linear (T : ℝ) (X : Line → ℝ) :=
  ∀ p q, Cycle T p → Cycle T q → ∀ a : ℝ, X (p-a • q) = X p-a*X q

structure Loop (T : ℝ) (k : Line) (D : ℝ) (X Y : Line → ℝ) : Prop where
  pos : 0 < T
  sign : size T k = |avg T k|
  nonzero : avg T k ≠ 0
  twist : Cycle T k
  bound : 0 ≤ D
  first : Linear T X
  second : Linear T Y
  zero : Y 1 = 0
  x : ∀ q, Cycle T q → ∀ B, (∀ t, |q t| ≤ B) → |X (deriv q)| ≤ D*B
  y : ∀ q, Cycle T q → ∀ B, (∀ t, |q t| ≤ B) → |Y (deriv q) - X (q*k)| ≤ D*B

variable {X Y : Line → ℝ}

lemma mul_size (hp : Cycle T p) (hq : Cycle T q) (hb : ∀ t, |p t| ≤ B) :
    size T (p*q) ≤ B*size T q := by
  rw [size,size,← integral_const_mul]
  refine integral_mono (hp.mul hq).int.abs (hq.int.abs.const_mul B) ?_
  intro x
  simpa [abs_mul] using mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (q x))

namespace Loop
variable (H : Loop T k D X Y)
include H

lemma fixed : |X k| ≤ D := by
  have hz : Y 0 = 0 := by simpa using H.second 1 1 (Cycle.one T) (Cycle.one T) 1
  simpa only [deriv_one,hz,zero_sub,one_mul,mul_one,abs_neg] using
    H.y 1 (Cycle.one T) 1 (fun t => by simp)

lemma size_pos : 0 < size T k := H.sign.symm ▸ abs_pos.mpr H.nonzero

lemma x_bound (hp : Cycle T p) :
    |X p| ≤ (2*D + D/size T k)*size T p := by
  obtain ⟨q,hq,he,hb⟩ := hp.corrected H.pos H.twist H.sign H.nonzero
  have hi := H.x q hq _ hb
  rw [he,H.first _ _ hp H.twist] at hi
  have hl : |avg T p/avg T k * X k| ≤ size T p / size T k * D := by
    rw [abs_mul,abs_div,← H.sign]
    exact mul_le_mul (div_le_div_of_nonneg_right (avg_le T p) H.size_pos.le)
      H.fixed (abs_nonneg _) (div_nonneg (size_nonneg ..) H.size_pos.le)
  have hh := (abs_add_le _ _).trans (add_le_add hi hl)
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by ring)

lemma y_bound (hp : Cycle T p) :
    |Y p| ≤ (4*D + 4*D*size T k)*size T p := by
  obtain ⟨q,hq,he,hb⟩ := hp.corrected H.pos (Cycle.one T)
    (by rw [avg_one H.pos,size_one H.pos,abs_of_pos H.pos]) (by rw [avg_one H.pos];exact H.pos.ne')
  have hi := H.y q hq _ hb
  rw [he,H.second _ _ hp (Cycle.one T),H.zero,mul_zero,sub_zero] at hi
  have hd := H.bound
  have hs := H.size_pos
  have hl := (H.x_bound (hq.mul H.twist)).trans (mul_le_mul_of_nonneg_left
    (mul_size hq H.twist hb) (by positivity))
  have hh := (abs_add_le _ _).trans (add_le_add hi hl)
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by field_simp; ring)

end Loop

end Tangential.CylReturn
