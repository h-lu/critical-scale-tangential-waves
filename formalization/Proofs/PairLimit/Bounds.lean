module
public import Proofs.PairLimit.Weak

/-! Coercivity bounds the front graph and the pair multiplied by the vanishing weight. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}

variable {θ A : ℕ → ℝ} {z : graph g.Ω} {X : ℕ → space b}


lemma bound_real {C p q L F G x y : ℝ} (hc : 0 < C) (hp : 1/2 ≤ p)
    (hq : 0 ≤ q) (hl : q ≤ 1/2) (hx : C*x*x ≤ F) (hy : C*y*y ≤ G)
    (h : p*F + q*G ≤ L) :
    x^2 ≤ 2*L/C ∧ q^2 * (x^2+y^2) ≤ 2*L/C := by
  have hf : 0 ≤ F := le_trans (by rw [mul_assoc,← sq]; positivity) hx
  have hg : 0 ≤ G := le_trans (by rw [mul_assoc,← sq]; positivity) hy
  have hw : q^2 ≤ q := by nlinarith [mul_nonneg hq (show 0 ≤ 1-q by linarith)]
  have hqf := mul_le_mul_of_nonneg_right (hw.trans (hl.trans hp)) hf
  have hqg := mul_le_mul_of_nonneg_right hw hg
  have hL : 0 ≤ L := (add_nonneg (mul_nonneg (by linarith) hf) (mul_nonneg hq hg)).trans h
  constructor
  · apply (le_div_iff₀ hc).mpr
    linarith only [hx,mul_le_mul_of_nonneg_right hp hf,mul_nonneg hq hg,h]
  · apply (le_div_iff₀ hc).mpr
    linarith only [hL,hqf,hqg,h,mul_le_mul_of_nonneg_left hx (sq_nonneg q),
      mul_le_mul_of_nonneg_left hy (sq_nonneg q)]

def scaled (θ : ℕ → ℝ) (X : ℕ → space b) (i : ℕ) :=
  ReflectLevel.right (θ i) • X i

lemma bounds (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode b S (θ i) (A i) (X i)) :
    ∃ K, (∀ i, ‖front b (X i)‖^2 ≤ K) ∧ (∀ i, ‖scaled θ X i‖^2 ≤ K) := by
  obtain ⟨C,hC,hl⟩ := S.coercive
  obtain ⟨L,hL⟩ := (ha.add_const S.offset).bddAbove_range
  have he (i : ℕ) := bound_real (p:=ReflectLevel.left (θ i)) hC
    (by unfold ReflectLevel.left; linarith [(hθ i).1]) (weights (hθ i)).2
    (by unfold ReflectLevel.right; linarith [(hθ i).1])
    (hl (front b (X i))) (hl (back b (X i)))
    ((hm i).value.le.trans (hL (mem_range_self i)))
  refine ⟨2*L/C,fun i => (he i).1,fun i => ?_⟩
  simpa only [scaled,size,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]
    using (he i).2

end Tangential.PairLimit
