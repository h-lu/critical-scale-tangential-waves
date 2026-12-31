module
public import Proofs.TailAxis.Green

/-! Both first-order invariants of every normal mode survive at the end of the cell. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

structure Law (c : Cells) (f g : Field) : Prop where
  value : P c f 0 = 1
  inv : ∀ {ν : ℝ} {φ : Line}, LineMode c.upper (ν^2) φ →
    ∀ z, energy φ ν f g z = energy φ ν f g 0
  bound : ∀ φ, Integrable φ → ∃ A B : ℝ, ∀ z,
    |Tail.proj φ f z| ≤ A*exp (c.μ*|z|) ∧ |Tail.proj φ g z| ≤ B*exp (c.μ*|z|)

variable {c : Cells} {f g : Field} {W : ℕ → Field} {x : ℕ → ℝ}

lemma law (hc : c.Lines) (hw : ∀ n, PositiveCell c.upper (W n))
    (ha : Tendsto (fun n => P c (W n) (x n)) atTop (𝓝 0))
    (hf : Limit c.μ (fun n => normalized c (W n) (x n)) f)
    (hg : Limit c.μ (fun n => dy (normalized c (W n) (x n))) g) : Law c f g := by
  have hp (n) : P c (W n) (x n) ≠ 0 := (Tail.proj_pos hc (hw n) _).ne'
  refine ⟨?_,?_,fun φ hφ => ?_⟩
  · have hu (n) : P c (normalized c (W n) (x n)) 0 = 1 := by
      simp only [P,normalized,Tail.proj,Pi.smul_apply,smul_eq_mul,shift,zero_add,
        mul_assoc,integral_const_mul]
      exact inv_mul_cancel₀ (hp n)
    exact tendsto_nhds_unique (hf.proj (Tail.mode_int hc hc.upper_mode.1) 0)
      (tendsto_const_nhds.congr fun n => (hu n).symm)
  · intro ν φ hφ z
    have hi := Tail.mode_int hc hφ
    have ht (t) : Tendsto (fun n => energy φ ν (normalized c (W n) (x n))
        (dy (normalized c (W n) (x n))) t) atTop (𝓝 (energy φ ν f g t)) :=
      (((hf.proj hi t).const_mul ν).sub (hg.proj hi t)).const_mul _
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique ((ht z).sub (ht 0)) ((load_vanish hf.tilt hi ha ν z).congr
      fun n => green hc ((hw n).shift (x n)) hφ (hp n) z)
  obtain ⟨A,hA⟩ := hf.estimate hφ
  obtain ⟨B,hB⟩ := hg.estimate hφ
  exact ⟨A,B,fun z => ⟨hA z,hB z⟩⟩

lemma decay {φ : Line} {ν : ℝ} (h : Law c f g) (hi : Integrable φ) (r : ℝ)
    (hr : |r| = 1) (hn : ν*r + c.μ < 0)
    (he : ∀ z, energy φ ν f g z = energy φ ν f g 0) (z : ℝ) :
    ν*Tail.proj φ f z - Tail.proj φ g z = 0 := by
  obtain ⟨A,B,hb⟩ := h.bound φ hi
  have hl : Tendsto (fun t => (|ν| * A+B)*exp ((ν*r+c.μ)*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)).const_mul (|ν| * A+B)
  have h0 : |energy φ ν f g 0| ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← he (r*t),energy,abs_mul,abs_of_pos (exp_pos _),add_mul (ν*r),exp_add,
      show ν*r*t = ν*(r*t) by ring,mul_left_comm (|ν| * A+B)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    refine (abs_sub _ _).trans ?_
    have hh := hb (r*t)
    rw [abs_mul r t,hr,one_mul,abs_of_nonneg ht] at hh
    rw [abs_mul,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hh.1 (abs_nonneg _)) hh.2
  exact (mul_eq_zero.mp ((he z).trans (abs_nonpos_iff.mp h0))).resolve_left (exp_pos _).ne'

end Tangential.TailAxis

