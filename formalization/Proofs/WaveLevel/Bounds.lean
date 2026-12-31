module
public import Proofs.WaveLevel.Variation

/-! Uniform tangency and differentiated multiplier bounds relative to the phase window. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm CylPath WaveTrial WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

open WaveOps WaveResidual

lemma velocity_bound (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      ‖J g.Ω (velocity d h I δ) - √(2*I) • direction d h I δ‖ ≤
        √(2*I)/4 * ‖direction d h I δ‖ := by
  obtain ⟨a,ha,hb⟩ := WaveQuasi.mass d
  obtain ⟨C,hC,hf⟩ := mass_jets d hP 1 (P+1+1) (by positivity)
  filter_upwards [hb,WaveEquation.data d hP,Wall.Jet.small_one,Wall.small_iff.mp hf,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1/(4*C) by positivity))]
    with h hm hz hh hu hs ht I n z hi δ
  have v := hz I n z hi
  have hl : h ≤ length d h I δ := le_of_sq_le_sq (by
    rw [v.length_sq,sq]
    exact (mul_le_mul_of_nonneg_right (show h ≤ a from le_of_lt hs) hh.1.le).trans
      (hm I n z δ)) (v.length_pos δ).le
  have he := hu I n z hi δ
  rw [iteratedDeriv_one,Real.rpow_add z.pos,Real.rpow_add z.pos,Real.rpow_one] at he
  rw [velocity,WaveEnergy.value_velocity v,WaveEquation.tangent,add_sub_cancel_left,v.direction_norm]
  apply le_trans he
  apply le_trans _ (mul_le_mul (div_le_div_of_nonneg_right (radius hh hP hi)
    (by norm_num : (0:ℝ) ≤ 4)) hl hh.1.le (by positivity))
  have hc := (lt_div_iff₀' (show 0 < 4*C by positivity)).mp ht
  linarith only [mul_lt_mul_of_pos_right hc (mul_pos (Real.rpow_pos_of_pos z.pos P) z.pos)]

lemma coefficient_bound (d : Built g c A I₀) (hP : 0 < P) (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      ∀ γ : ℝ, b*gapScale h I ≤ γ →
      |deriv (coefficient d h I) δ| ≤ γ*(√(2*I)/4) := by
  obtain ⟨C,hC,hf⟩ := flat_answer d hP 1 (P+2+1+P) (by positivity)
  filter_upwards [WaveEquation.data d hP,Wall.Jet.small_one,Wall.small_iff.mp hf,
    CylReturn.smaller d.range.1 (show 0 < 4*C by positivity) hb P]
    with h hz hh hu hs I n z hi δ γ hw
  have v := hz I n z hi
  have hβ : deriv (coefficient d h I) δ = (deriv (answer d h I) δ).2 :=
    ((WaveOps.scalar g.Ω).hasFDerivAt.comp_hasDerivAt δ
      (v.solved.1.differentiable (by simp) δ).hasDerivAt).deriv
  have he := hu I n z hi δ
  rw [iteratedDeriv_one,Real.rpow_add z.pos] at he
  rw [hβ,← Real.norm_eq_abs]
  apply le_trans ((norm_snd_le _).trans he)
  have ht := (hs I ⟨hi,z.act.2⟩).trans_le hw
  have hg : 0 < γ := lt_trans (mul_pos (by positivity) (Real.rpow_pos_of_pos hh.1 _)) ht
  linarith only [mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos z.pos P),
    mul_le_mul_of_nonneg_left (radius hh hP hi) hg.le]

end Tangential.WaveLevel
