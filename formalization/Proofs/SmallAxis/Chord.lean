module
public import Proofs.TailAxis.Uniform
public import Proofs.SmallGap.Near

/-! Uniform regularity for the normalized chord to the lower line. -/
@[expose] public noncomputable section
namespace Tangential.SmallAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates GrowingFlux

variable {c : Cells} {W R : Field} {r : ℝ}

def chord (c : Cells) (W : Field) (r : ℝ) := r⁻¹ • (W - liftLine c.w₀)

lemma mode (hc : c.Lines) : AxisLimit.Mode c.φ :=
  ⟨hc.lower_mode.1.decay hc.lower_confines,hc.lower_mode.2.2,hc.lower_mode.2.1⟩

lemma chord_dy (hc : c.Lines) (hw : PositiveCell c.upper W) (r : ℝ) :
    dy (chord c W r) = r⁻¹ • dy W := by
  rw [chord,dy_smul,dy_sub (hw.1.1.differentiable (by decide))
    (hc.positive_line.1.1.differentiable (by decide)),dy_line,sub_zero]

lemma chord_frame (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hr : UnitFrame W R) (ha : r ≠ 0) :
    Frame (dy (chord c W r)) R := by
  rw [chord_dy hc hw]
  exact scaled_frame hr.toFrame (inv_ne_zero ha)

lemma uniform_higher {Y : ℕ → Field} {a : ℕ → ℝ} {C : ℝ} (hc : c.Lines)
    (hw : ∀ n, PositiveCell c.upper (Y n))
    (hC : 0 < C) (hh : ∀ n p, |chord c (Y n) (a n) p| ≤ C) (m : ℕ) :
    Higher (Tilted 0) m (fun n => chord c (Y n) (a n)) := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨d,hd⟩ := hc.isUpper.confines.lower
  let L := liftLine c.w₀
  have hl : PositiveCell c.upper L := hc.positive_line
  let Z : ℕ → Field := (fun _ _ => (2:ℝ)) * (fun _ => liftLine c.upper) - Y - (fun _ => L)
  refine Tail.higher (F:=fun i => chord c (Y i) (a i)) (V:=Z) (d:=d+B+B) le_rfl hC (fun i =>
    (((hw i).smooth hc.isUpper).sub (hl.smooth hc.isUpper)).const_smul (a i)⁻¹)
    (fun i x => by rw [zero_mul,exp_zero,mul_one]; exact hh _ _) ?_ ?_ ?_ m
  · intro i
    change lap ((a i)⁻¹ • (Y i - L)) = Z i * ((a i)⁻¹ • (Y i - L))
    rw [lap_smul]
    ext x
    simp only [Z,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine]
    rw [lap_sub (hw i).1.1.contDiffAt hl.1.1.contDiffAt]
    linear_combination (a i)⁻¹ * (hl.1.2 x) - (a i)⁻¹ * ((hw i).1.2 x)
  · intro i x
    simp only [Z,Pi.sub_apply,Pi.mul_apply,liftLine]
    linarith only [hd x.1,((hw i).bound x).trans (hb _ (hw i)),(hl.bound x).trans (hb _ hl)]
  intro n
  have hx {X : ℕ → Field} (h : ∀ i, PositiveCell c.upper (X i)) : Higher Growth n X :=
    Higher.map (fun _ h => h.growth) (deficits hc.isUpper hB h
      (fun i x _ => ((h i).2.1.le_sup x).trans (hb _ (h i))) (fun i => (h i).smooth hc.isUpper) n)
  exact Higher.sub Growth.sub (Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul
    (higher_const ℕ 2 n) (upper ℕ hc.isUpper n)) (hx hw)) (hx (fun _ => hl))

end Tangential.SmallAxis

