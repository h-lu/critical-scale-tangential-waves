module
public import Proofs.LevelSplit.Swap

/-! Splitting the reflected Rayleigh difference without dividing by either weight. -/
@[expose] public noncomputable section
namespace Tangential.LevelSplit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h η a : ℝ} {u R : Field} {w : Double} {v t : Jet} {n : ℕ}

open TubeWeak DeformGap

lemma quadratic (S : Wall.System g h u) (hv : HOne g.Ω v) (ht : HOne g.Ω t) (η a : ℝ) :
    mean η (power g h u a v) (power g h u a t) =
      power g h u a (DeformGap.mix η v t) + (1-η^2) * power g h u a (delta v t) := by
  obtain ⟨x,hx⟩ := encode hv
  obtain ⟨y,hy⟩ := encode ht
  have hm := (hx.smul ((1+η)/2)).add (hy.smul ((1-η)/2))
  have hd := (hx.add (hy.smul (-1))).smul (2:ℝ)⁻¹
  simp only [neg_one_smul,← sub_eq_add_neg] at hd
  unfold DeformGap.mix delta mean
  rw [power_id S hx,power_id S hy,power_id S hm,power_id S hd]
  simp only [map_add,map_smul,map_sub,add_apply,sub_apply,smul_apply,smul_eq_mul,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

lemma blocks (S : Wall.System g h u) (hw : g.reflectedD h R w) (η a : ℝ) :
    g.reflectedForm h u η w - a * g.reflectedMass η w =
      power g h u a (averageMap η w) + (1-η^2)*power g h u a (delta w.1 w.2) := by
  change _ = power g h u a (DeformGap.mix η w.1 w.2) + _
  rw [← quadratic S hw.1 hw.2.1]
  unfold Geometry.reflectedForm Geometry.reflectedMass mean power
  ring

def AntiNonneg (g : Geometry) (h : ℝ) (u R : Field) :=
  ∀ v, Anti g h R v → 0 ≤ g.Q h u v

lemma average_pass (b : Family g h u R) (hp : AntiNonneg g h u R)
    (hη : η ∈ Icc (0:ℝ) 1) (ha : a ≤ 0) (hw : Pass g h u R η a w) :
    g.BelowLevel h u a (averageMap η w) := by
  obtain ⟨hd,_,hq⟩ := hw
  have hv : HOne g.Ω (averageMap η w) := form_add (form_smul hd.1 ((1+η)/2))
    (form_smul hd.2.1 ((1-η)/2))
  have hk : 0 ≤ 1-η^2 := by nlinarith [hη.1,hη.2]
  have he : 0 ≤ power g h u a (delta w.1 w.2) := sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg ha (mass_sq_nonneg _ _)).trans
      (hp _ (anti b.tube hd)))
  have hf := sub_neg.mpr hq
  rw [blocks b.S hd] at hf
  have hh := (le_add_of_nonneg_right (mul_nonneg hk he)).trans_lt hf
  unfold power at hh
  refine ⟨hv,?_,sub_neg.mp hh⟩
  refine (mass_sq_nonneg g.Ω (averageMap η w).1).lt_of_ne fun hm => ?_
  have hb := b.nonneg hv
  unfold Family.energy at hb
  change 0 = g.mass (averageMap η w) at hm
  rw [← hm,mul_zero,add_zero] at hb
  rw [← hm,mul_zero,sub_zero] at hh
  exact hh.not_ge hb

end Tangential.LevelSplit
