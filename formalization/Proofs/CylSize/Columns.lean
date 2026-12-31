module
public import Proofs.CylSize.Envelope

/-! Uniform control of the moving Cartesian derivatives across the collapsed orbit. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylColumns CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {v : Pt} {C D T : ℝ} {f k : Field}


lemma dir_le (hv : v = er ∨ v = et) (α : ℝ) : ‖dir v α‖ ≤ 1 := by
  rcases hv with rfl | rfl <;>
    simp [dir,PhaseSection.insert,arm_r,arm_t,Prod.norm_def,Real.norm_eq_abs,
      Real.abs_sin_le_one,Real.abs_cos_le_one]

lemma estimate (d : Built g c A I₀) {F : ℝ → Profile}
    (hf : PhaseBound.Rapid (PhaseWindow.window I₀) n F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I →
      ∀ δ v, v = er ∨ v = et → Bound (C*h^n) (column d h ρ I δ (F h) v) := by
  obtain ⟨C,hC,hb⟩ := hf.estimate 1 1
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh ρ I z δ v hv x
  let p := d.approx.longPoint h ρ I δ x
  have he := hh p (z.point δ x)
  rw [norm_iteratedFDeriv_one] at he
  change exp (1*|x.1|) * ‖fderiv ℝ (F h) p‖ ≤ C*h^n at he
  rw [column,← Real.norm_eq_abs]
  refine ((fderiv ℝ (F h) p).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (dir_le hv _)).trans ?_)
  rwa [envelope,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀' (exp_pos _)]

lemma error_estimate (d : Built g c A I₀) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I →
      ∀ δ v, v = er ∨ v = et → Bound (C*h^n) (error d h ρ I δ v) :=
  estimate d (PhaseDefect.force d n)

lemma col_estimate (d : Built g c A I₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I →
      ∀ δ v, v = er ∨ v = et →
        Bound C (E d h ρ I δ v) ∧ Bound C (J d h ρ I δ v) := by
  obtain ⟨C,hC,hb⟩ := estimate d (PhaseWindow.actualW d)
  obtain ⟨D,hD,he⟩ := estimate d (PhaseMetric.actual_momentum d)
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hb,he] with h hh hk ρ I z δ v hv
  rw [col_E z,col_J z]
  exact ⟨(hh ρ I z δ v hv).mono (by simpa using hD.le),
    (hk ρ I z δ v hv).mono (by simpa using hC.le)⟩

lemma E_reg (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    ContDiff ℝ ∞ (E d h ρ I δ v) :=
  (E_smooth z v).comp (f:=fun x : Pt => (δ,x)) (by fun_prop)

lemma J_reg (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    ContDiff ℝ ∞ (J d h ρ I δ v) :=
  (J_smooth z v).comp (f:=fun x : Pt => (δ,x)) (by fun_prop)

lemma E_period (z : Circuit d h ρ I n) (δ : ℝ) (v : Pt) :
    Smooth (g.ell/h) (E d h ρ I δ v) := ⟨E_reg z.toPath δ v,E_per z δ v⟩

lemma J_period (z : Circuit d h ρ I n) (δ : ℝ) (v : Pt) :
    Smooth (g.ell/h) (J d h ρ I δ v) := ⟨J_reg z.toPath δ v,J_per z δ v⟩

end Tangential.CylSize
