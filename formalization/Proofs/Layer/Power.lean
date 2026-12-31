module
public import Proofs.Layer.Patch

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma _root_.Tangential.Wall.small_iff {P : ℝ → Prop} :
    Small P ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), P t :=
  mem_nhdsGT_iff_exists_Ioo_subset.symm

variable {g : Geometry} {C : ℝ}

namespace Patch
variable (b : Patch g) (hC : 0 < C)

lemma ratio (i : Sample g C) (r : ℝ) (hr : |r| < g.r₀) :
    (fun y => (i.u - g.m) (g.tube y r)) = i.h • (b.model hC).error g i r := by
  funext y
  obtain ⟨hm,hs⟩ := tube_valid b.geo y hr
  have he : Real.sign ((b.model hC).q (g.tube y r)) = Real.sign r := by
    change Real.sign (b.q _) = _
    rw [b.q_eq (b.band hm),hs]
  let z := (b.model hC).path g i r y
  have hz : i.h • z = g.tube y r := (b.model hC).path_eq _ _ _ _
  have hh : i.h • z ∈ b.O := hz.symm ▸ b.band hm
  rw [Pi.smul_apply,(b.model hC).error_eq i r y he,(b.model hC).q_eq]
  change (i.u-g.m) _ = i.h * (b.U i z - |b.q (i.h • z)/i.h|)
  rw [b.u_eq i z hh,b.q_eq hh,hz,abs_div,abs_of_pos i.sol.1,
    ← sub_div,mul_div_cancel₀ _ i.sol.1.ne',Pi.sub_apply,Geometry.m,sub_add_eq_sub_sub]

lemma derivative_bound (n : ℕ) (B : ℝ) (i : Sample g C) (r y : ℝ) (hr : |r| < g.r₀)
    (ht : |(i.h ^ n • iteratedDeriv n ((b.model hC).error g i r)) y| ≤ B) :
    |iteratedDeriv n (fun t => (i.u-g.m) (g.tube t r)) y| ≤ B * i.h^(1-(n:ℝ)) := by
  rw [b.ratio hC i r hr,iteratedDeriv_const_smul_field,smul_eq_mul,abs_mul,abs_of_pos i.sol.1,
    Real.rpow_sub i.sol.1,Real.rpow_one,Real.rpow_natCast,← mul_div_assoc,
    le_div_iff₀ (pow_pos i.sol.1 _)]
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pow_pos i.sol.1 _)] at ht
  linarith only [mul_le_mul_of_nonneg_right ht i.sol.1.le]

include b hC in
lemma each (n : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ u, g.Solution h u → g.Size (u-g.m) (C*h) → ∀ y r, |r| < g.r₀ →
    |iteratedDeriv n (fun t => (u-g.m) (g.tube t r)) y| ≤ B * h^(1-(n:ℝ)) := by
  have he := (b.model hC).all_error b.geo b.band (b.q_eq.mono b.band) n
  obtain ⟨B,hB,h⟩ := he.last.2
  refine ⟨B,hB,?_⟩
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ)<1))] with
    t ht h₁ u hu hs y r hr
  let i : Sample g C := ⟨t,u,le_of_lt h₁,hu,hs⟩
  exact b.derivative_bound hC n B i r y hr (ht i rfl r hr y)

end Patch

end Tangential.Wall.Layer
