module
public import Proofs.CapOrbit.Free

/-! Uniformly flat residual of each free rotation in the same divergence equation. -/
@[expose] public noncomputable section
namespace Tangential.CapOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection CylPath WaveSheet CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma normal_eq (d : Built g c A I₀) (h I δ : ℝ) (x : Pt) :
    dy (CapField.normal (CapField.metric d h) (free d h I δ)) x =
      sDer (fun z => d.approx.metric g h z * sDer (d.W h) z) (point d h I δ x) := rfl

lemma equation (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      CapField.force (CapField.metric d h) (CapField.state d h) (free d h I δ) x =
        PhaseDefect.physical d h (point d h I δ x) := by
  filter_upwards [(PhaseMetric.actual_momentum d).reg] with h ht I z δ x
  have hd : DifferentiableAt ℝ (d.approx.momentum g h) (point d h I δ x) :=
    (ht _ (point_mem z δ x)).differentiableAt (by simp)
  rw [CapField.force,Pi.sub_apply,Pi.sub_apply,velocity z,normal_eq,x_deriv z δ hd]
  rfl

lemma residual_bound (d : Built g c A I₀) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      |CapField.force (CapField.metric d h) (CapField.state d h) (free d h I δ) x| ≤ C*h^n := by
  obtain ⟨C,hC,hb⟩ := CapDrift.error_est d n
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,equation d] with h he ht I z δ x
  rw [ht I z δ x]
  exact he _ (CapEmbed.in_zone (h*x.1) ((zed_act z.act.1 d h δ x.1).trans_le z.act.2)) x.2

lemma difference_error (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ∀ I, Path d h 1 I → ∀ δ x,
      |CapField.defects d h f x -
        CapField.force (CapField.metric d h) (CapField.state d h) (free d h I δ) x| ≤ C*h^n := by
  obtain ⟨C,hC,hc⟩ := CapField.residual_bound d hl hb n
  obtain ⟨K,hK,hk⟩ := residual_bound d n
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [hc,hk] with h he ht f hf I z δ x
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (he f hf x) (ht _ z δ x))

end Tangential.CapOrbit
