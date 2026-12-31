module
public import Proofs.ModeWeight.Lattice

/-! Monotone Lipschitz primitives and the limit of increments on scaled intervals. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeLimit SectionJets SectionSample SmoothLimit ModePeak

variable {c : Cells} {g : Geometry} {σ τ : Line} {A : ℝ → Field}
  {h y z a t L η : ℝ} {H Y D : Steps} {N : ℕ → ℕ}
  {F U : Solutions} {f r W R : Field}

def primitive (τ : Line) (y : ℝ) := ∫ x in (0:ℝ)..y, τ x

structure BoundedStep (τ : Line) (L : ℝ) : Prop where
  meas : Measurable τ
  bound : ∀ y, τ y ∈ Icc 0 L

namespace BoundedStep

variable (v : BoundedStep τ L)
include v

lemma norm_le (x : ℝ) : ‖τ x‖ ≤ L := by
  rw [Real.norm_eq_abs,abs_of_nonneg (v.bound x).1]
  exact (v.bound x).2

lemma int (s t : ℝ) : IntervalIntegrable τ volume s t :=
  (intervalIntegrable_const (c:=L)).mono_fun v.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => (v.norm_le x).trans (le_abs_self _))

lemma change (s t : ℝ) : primitive τ s - primitive τ t = ∫ x in t..s, τ x :=
  intervalIntegral.integral_interval_sub_left (v.int _ _) (v.int _ _)

lemma scale : ModePeak.Scale (primitive τ) L := by
  have hl (s t : ℝ) : |primitive τ s-primitive τ t| ≤ L*|s-t| := by
    rw [v.change,← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => v.norm_le x)
  have hL := (v.bound 0).1.trans (v.bound 0).2
  have hh : LipschitzWith ⟨L,hL⟩ (primitive τ) :=
    lipschitzWith_iff_dist_le_mul.mpr (fun s t => by rw [Real.dist_eq,Real.dist_eq]; exact hl s t)
  refine ⟨hh.continuous,fun s t hst => sub_nonneg.mp ?_,hl⟩
  rw [v.change]
  exact intervalIntegral.integral_nonneg_of_forall hst (fun x => (v.bound x).1)

lemma increment (hp : 0 < h) (y t : ℝ) :
    (primitive τ (y+h*t) - primitive τ y)/h = ∫ x in (0:ℝ)..t, τ (y+h*x) := by
  rw [v.change]
  have he := intervalIntegral.integral_comp_mul_add (a:=0) (b:=t) τ hp.ne' y
  simp only [mul_zero,add_zero,smul_eq_mul,add_comm _ y] at he
  rw [he,div_eq_inv_mul]

end BoundedStep

lemma slope {G : ℕ → Line} (hb : ∀ n, BoundedStep (G n) L) (hp : ∀ n, 0 < H n)
    (he : ∀ s, Tendsto (fun n => G n (Y n+H n*s)) atTop (𝓝 a)) (t : ℝ) :
    Tendsto (fun n => (primitive (G n) (Y n+H n*t)-primitive (G n) (Y n))/H n)
      atTop (𝓝 (a*t)) := by
  simp_rw [fun n => (hb n).increment (hp n)]
  rw [show a*t = ∫ _x in (0:ℝ)..t, a by simp [mul_comm]]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
    (Eventually.of_forall fun n => ((hb n).meas.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x _ => (hb n).norm_le _)
    intervalIntegrable_const (Eventually.of_forall fun x _ => he x)

end Tangential.ModeWeight
