module
public import Proofs.TailAxis.Section

/-! The quadratic forcing disappears in both scalar Green identities at a vanishing projection scale. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

variable {c : Cells} {φ : Line} {ν r : ℝ} {W : Field} {F : ℕ → Field}

def energy (φ : Line) (ν : ℝ) (f g : Field) (z : ℝ) :=
  exp (ν*z) * (ν*Tail.proj φ f z - Tail.proj φ g z)

def load (φ : Line) (ν : ℝ) (f : Field) (z : ℝ) :=
  ∫ t in (0:ℝ)..z, exp (ν*t)*Tail.source φ f t

lemma load_vanish {a : ℕ → ℝ} (ht : Tilted r F)
    (hi : Integrable φ) (ha : Tendsto a atTop (𝓝 0)) (ν z : ℝ) :
    Tendsto (fun i => a i * load φ ν (F i) z) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := envelope ht
  let m (t : ℝ) := exp (ν*t) *
    (C^2 * (∫ s, |φ s|) * exp (-(2*(-r))*|t|))
  have hm : Continuous m := by unfold m; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_uIcc (a:=(0:ℝ)) (b:=z)).bddAbove_image hm.continuousOn
  have hk (n) : ‖load φ ν (F n) z‖ ≤ B * |z-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) fun t ht' => ?_
    have hp : |Tail.source φ (F n) t| ≤ C^2*(∫ s, |φ s|)*exp (-(2*(-r))*|t|) :=
      Tail.source_bound hi (b:=-r) (by simpa only [neg_neg] using (fun s => hb n s t))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans
      (hB ⟨t,uIoc_subset_uIcc ht',rfl⟩)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun i => ‖a i‖ * (B*|z-0|)) atTop (𝓝 0) by
      simpa using ha.norm.mul_const (B*|z-0|))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hk n) (norm_nonneg _)

lemma green (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hφ : LineMode c.upper (ν^2) φ) (hr : r ≠ 0) (z : ℝ) :
    r * load φ ν (r⁻¹ • W) z =
    energy φ ν (r⁻¹ • W) (dy (r⁻¹ • W)) z - energy φ ν (r⁻¹ • W) (dy (r⁻¹ • W)) 0 := by
  have hp (f : Field) (t : ℝ) : Tail.proj φ (r⁻¹ • f) t = r⁻¹ * Tail.proj φ f t := by
    simp only [Tail.proj,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  have he : load φ ν (r⁻¹ • W) z = (r⁻¹)^2 * load φ ν W z := by
    rw [load,load,← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    rw [mul_left_comm ((r⁻¹)^2)]
    simp only [Tail.source,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc,integral_const_mul]
  rw [he,load,Tail.wave_green hc hφ hw,dy_smul]
  simp only [energy,hp]
  field_simp

end Tangential.TailAxis

