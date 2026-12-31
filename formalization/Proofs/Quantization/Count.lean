module
public import Proofs.Quantization.Roots

/-! Closed detuning bands and the integer winding count. -/
@[expose] public noncomputable section
namespace Tangential.Quantized
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

lemma integer_count {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    |((Icc ⌈x⌉₊ ⌊y⌋₊).ncard : ℝ) - (y-x)| ≤ 1 := by
  have hxy : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.ceil_le.mpr (by
    push_cast
    exact hy.trans (Nat.lt_floor_add_one y).le)
  rw [ncard_Icc_nat,Nat.cast_sub hxy,Nat.cast_add,Nat.cast_one,abs_le]
  constructor
  · linarith only [Nat.lt_floor_add_one y,Nat.ceil_lt_add_one hx.le]
  · linarith only [Nat.floor_le (hx.le.trans hy),Nat.le_ceil x]

lemma count {d₁ d₂ : ℝ} (hh : 0 < h) (hd : d₁ ≤ d₂) (hu : d₂ < b.p.Dh g h 0) :
    (b.windings g h d₁ d₂).Finite ∧
    |((b.windings g h d₁ d₂).ncard : ℝ) - (d₂-d₁)/(tau*h)| ≤ 1 := by
  let x := (b.p.Dh g h 0 - d₂)/(tau*h)
  let y := (b.p.Dh g h 0 - d₁)/(tau*h)
  have ht := mul_pos tau_pos hh
  have hx : 0 < x := div_pos (sub_pos.mpr hu) ht
  have hy : x ≤ y := div_le_div_of_nonneg_right (sub_le_sub_left hd _) ht.le
  have he : b.windings g h d₁ d₂ = Icc ⌈x⌉₊ ⌊y⌋₊ := by
    ext n
    change (1 ≤ n ∧ b.p.d g h n ∈ Icc d₁ d₂) ↔ _
    rw [mem_Icc,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (hx.le.trans hy)]
    have hp (hxn : x ≤ n) : 1 ≤ n := by
      have hp : (0:ℝ) < n := hx.trans_le hxn
      exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
    have h₁ : x ≤ n ↔ b.p.d g h n ≤ d₂ := by
      unfold x
      rw [div_le_iff₀ ht,Approximation.d]
      constructor <;> intro hj <;> linarith only [hj]
    have h₂ : (n:ℝ) ≤ y ↔ d₁ ≤ b.p.d g h n := by
      unfold y
      rw [le_div_iff₀ ht,Approximation.d]
      constructor <;> intro hj <;> linarith only [hj]
    exact ⟨fun hn => ⟨h₁.mpr hn.2.2,h₂.mpr hn.2.1⟩,
      fun hn => ⟨hp hn.1,h₂.mp hn.2,h₁.mp hn.1⟩⟩
  have hs : (d₂-d₁)/(tau*h) = y-x := by unfold x y; ring
  rw [he,hs]
  exact ⟨finite_Icc ..,integer_count hx hy⟩

end Tangential.Quantized
