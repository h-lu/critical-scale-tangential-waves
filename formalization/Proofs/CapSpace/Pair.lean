module
public import Proofs.CapSpace.Mass

/-! Comparison with the frozen section norm and the original symplectic pairing. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

def toSpace (X : Pair) : Space := (pack X.1,pack X.2)
def skew (x y : Space) := ⟪x.1,y.2⟫ - ⟪x.2,y.1⟫

lemma difference (hX : squarePair X) (hY : squarePair Y) : squarePair (X-Y) :=
  ⟨hX.1.sub hY.1,hX.2.sub hY.2⟩

lemma pair_sub (hX : squarePair X) (hY : squarePair Y) :
    toSpace (X-Y) = toSpace X - toSpace Y :=
  Prod.ext (sub hX.1 hY.1) (sub hX.2 hY.2)

lemma pair_norm (hX : squarePair X) :
    sectionNorm X = √(‖pack X.1‖^2 + ‖pack X.2‖^2) := by
  rw [sectionNorm,integral_add hX.1.integrable_sq hX.2.integrable_sq,
    square_norm hX.1,square_norm hX.2]

lemma pair_bounds (hX : squarePair X) :
    ‖toSpace X‖ ≤ sectionNorm X ∧ sectionNorm X ≤ 2*‖toSpace X‖ := by
  rw [pair_norm hX,Prod.norm_def,toSpace]
  let a := ‖pack X.1‖
  let b := ‖pack X.2‖
  change max a b ≤ √(a^2+b^2) ∧ √(a^2+b^2) ≤ 2*max a b
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hl := Real.sqrt_nonneg (a^2+b^2)
  have hu := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  rcases le_total a b with h|h
  · rw [max_eq_right h]; constructor <;> nlinarith
  rw [max_eq_left h]; constructor <;> nlinarith

lemma compare (hX : squarePair X) (hY : squarePair Y) :
    ‖toSpace X - toSpace Y‖ ≤ sectionDistance X Y ∧
      sectionDistance X Y ≤ 2*‖toSpace X - toSpace Y‖ := by
  rw [← pair_sub hX hY]
  exact pair_bounds (difference hX hY)

lemma skew_eq (hX : squarePair X) (hY : squarePair Y) :
    skew (toSpace X) (toSpace Y) = omega X Y := by
  rw [skew,toSpace,toSpace,product hX.1 hY.2,product hX.2 hY.1,omega]
  exact (integral_sub (hX.1.integrable_mul hY.2) (hX.2.integrable_mul hY.1)).symm

lemma skew_self (x : Space) : skew x x = 0 := sub_eq_zero.mpr (real_inner_comm _ _)
lemma swap (x y : Space) : skew x y = -skew y x := by
  rw [skew,skew,real_inner_comm x.1,real_inner_comm x.2,neg_sub]

lemma skew_bound (x y : Space) : |skew x y| ≤ 2*‖x‖*‖y‖ := by
  rw [skew,two_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm ..).trans ?_)
    ((abs_real_inner_le_norm ..).trans ?_))
  · exact mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _)

lemma skew_add (x y z : Space) : skew x (y+z) = skew x y + skew x z := by
  simp only [skew,Prod.fst_add,Prod.snd_add,inner_add_right]
  ring

lemma skew_sub (x y z : Space) : skew x (y-z) = skew x y - skew x z := by
  simp only [skew,Prod.fst_sub,Prod.snd_sub,inner_sub_right]
  ring

lemma skew_scale (x y : Space) (r : ℝ) : skew x (r • y) = r*skew x y := by
  simp only [skew,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,mul_sub]

end Tangential.CapSpace
