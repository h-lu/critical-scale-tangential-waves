module
public import Proofs.WaveOps.Matrix
public import Proofs.PhaseGraph.Fredholm

/-! Invertibility and a polynomial inverse bound for the two-component graph equation. -/
@[expose] public noncomputable section
namespace Tangential.WaveOps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi WaveBorder

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {U : Wall.System g h u} {X Y : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


lemma lift_bound (hK : 1 ≤ K) (hD : 0 ≤ D) (hs : 1 ≤ K*h^2)
    (hp : a ≤ 6*K^2*D) (ht : h^2*(b-a) ≤ D+3*K*D+K*a) :
    b ≤ 16*K^4*D := by
  have h₀ := one_pos.trans_le hK
  have h₁ := le_mul_of_one_le_left hD hK
  have h₂ := mul_le_mul_of_nonneg_left h₁ h₀.le
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₀.le
  have h₄ := mul_le_mul_of_nonneg_left h₃ h₀.le
  rcases le_total b a with he|he
  · linarith only [he,hp,h₁,h₂,h₃,h₄,hD]
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left ht h₀.le,mul_le_mul_of_nonneg_left hp (sq_nonneg K),
    hp,h₁,h₂,h₃,h₄]

lemma lower (q : Size U X R γ K) (v : Coord g.Ω) :
    ‖v‖ ≤ 16*K^4 * ‖matrix U X v‖ := by
  let D := ‖matrix U X v‖
  have hf : ‖(matrix U X v).1‖ ≤ D := norm_fst_le _
  have hh : |⟪massOf g.Ω v,J g.Ω X⟫| ≤ D := by
    rw [real_inner_comm,← Real.norm_eq_abs]; exact norm_snd_le (matrix U X v)
  obtain ⟨hy,hb,ht⟩ := q.estimates (action U X v) hf hh
  have hk := q.positive
  have hd : 0 ≤ D := norm_nonneg _
  rw [Prod.norm_def,Real.norm_eq_abs]
  apply max_le
  · apply lift_bound q.one hd q.diffusion hy
    have he : h^2 • (v.1-massOf g.Ω v) =
        (matrix U X v).1 + v.2 • J g.Ω X - Wall.mult U.w (massOf g.Ω v) := by
      rw [apply]; simp
    have hg := (norm_sub_le ((matrix U X v).1 + v.2 • J g.Ω X)
      (Wall.mult U.w (massOf g.Ω v))).trans (add_le_add (norm_add_le ..)
        (q.potential (graphOf g.Ω v)))
    rw [← he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg h)] at hg
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_norm_le ..) (sq_nonneg _))
    exact hg.trans (add_le_add (add_le_add hf hb) le_rfl)
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num : (3:ℝ) ≤ 16)
      (pow_le_pow_right₀ q.one (by decide : 2 ≤ 4)) (by positivity) (by norm_num)) hd)

lemma invertible (q : Size U X R γ K) : (matrix U X).IsInvertible := by
  let A : Coord g.Ω →L[ℝ] Coord g.Ω := h^2 • 1
  have hu : IsUnit A := by
    have hh := (isUnit_iff_ne_zero.mpr (sq_pos_of_pos U.positive).ne').map
      (algebraMap ℝ (Coord g.Ω →L[ℝ] Coord g.Ω))
    rwa [Algebra.algebraMap_eq_smul_one] at hh
  refine CylPatch.as_inv (PhaseGraph.perturb hu (compact_part U X) (fun v hv => ?_))
  have he := lower q v
  rw [hv,norm_zero,mul_zero] at he
  exact norm_le_zero_iff.mp he

lemma bound (q : Size U X R γ K) : ‖(matrix U X).inverse‖ ≤ 16*K^4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have he := lower q ((matrix U X).inverse v)
  rwa [((invertible q).inverse_apply_eq.mp rfl).symm] at he

end Tangential.WaveOps
