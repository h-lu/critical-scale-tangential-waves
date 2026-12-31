module
public import Proofs.LevelPower.Span

/-! Normalization of the common starting vector and of forward spectral powers. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

variable (r : S.Resolution) {b : Setup g h R}

lemma unit (l : Inverse b S k d) (ht : ¬ Trials g h u R (d-k) m) (n : ℕ) :
    ∃ z : Coeff m, ‖J g.Ω (span r z)‖ = 1 ∧ ∀ j ≤ n+1, l.size (span r z) j ≤ 1 := by
  obtain ⟨z,hz,he⟩ := l.obstruction (fun i => r.vec i.val) n ht
  let t := ‖J g.Ω (span r z)‖⁻¹
  have hp := positive r hz
  have hs : span r (t • z) = t • span r z := by
    simp only [span,System.Resolution.combine,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  have hm : |t| * ‖J g.Ω (span r z)‖ = 1 := by
    rw [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  refine ⟨t • z,?_,fun j hj => ?_⟩
  · rw [hs,map_smul,norm_smul,Real.norm_eq_abs,hm]
  rw [hs,l.scale]
  exact (mul_le_mul_of_nonneg_left (he _ hj) (abs_nonneg t)).trans_eq hm

lemma lower (hb : Floor g h u k) (i : ℕ) : 1 ≤ r.l i + k := by
  have hh := controls S hb (r.vec i)
  rw [LevelInverse.apply,r.eigen,r.mass,real_inner_self_eq_norm_sq,
    r.basis.orthonormal.norm_eq_one i] at hh
  linarith only [hh]

def factor (k a : ℝ) (i : ℕ) := (r.l i + k) / (k+a)
def next (k a : ℝ) (z : Coeff m) : Coeff m := fun i => factor r k a i.val * z i

lemma step (hd : 0 < k+a) (z : Coeff m) (x : graph g.Ω) :
    shifted S k (span r z) x = (k+a)*⟪J g.Ω (span r (next r k a z)),J g.Ω x⟫ := by
  rw [against]
  simp only [span,System.Resolution.combine,map_sum,map_smul,r.mass,sum_inner,
    real_inner_smul_left,Finset.mul_sum,next,factor,System.Resolution.coef]
  exact Finset.sum_congr rfl fun i _ => by field_simp

lemma contract (hb : Floor g h u k) (hd : 0 < k+a) (hl : ∀ i : Fin m, r.l i.val ≤ a)
    (z : Coeff m) : ‖J g.Ω (span r (next r k a z))‖ ≤ ‖J g.Ω (span r z)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mass,mass]
  apply Finset.sum_le_sum
  intro i _
  have h₀ : 0 ≤ factor r k a i.val :=
    div_nonneg (zero_le_one.trans (lower r hb i.val)) hd.le
  have h₁ : factor r k a i.val ≤ 1 := (div_le_one hd).mpr (by linarith only [hl i])
  rw [next,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h₀ h₁)

end Tangential.LevelPower
