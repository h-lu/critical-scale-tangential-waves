module
public import Proofs.CapDrift.Quadratic

/-! The uncut profile on each exact rotation of the approximate first order system. -/
@[expose] public noncomputable section
namespace Tangential.CapOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection CylPath WaveSheet CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

def free (d : Built g c A I₀) (h I δ : ℝ) : Field :=
  WaveSheet.read d h I δ (d.W h)

def zed (d : Built g c A I₀) (h I δ t : ℝ) :=
  polar I (phase d h 1 I δ t)

lemma center (hh : d.Valid h) : Path d h 1 0 :=
  ⟨hh,right_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr d.range.1.le⟩

lemma zed_zero (d : Built g c A I₀) (h t : ℝ) : zed d h 0 0 t = 0 := by
  simp [zed,polar]

lemma zed_act (hi : 0 ≤ I) (d : Built g c A I₀) (h δ t : ℝ) :
    action (zed d h I δ t) = I := PhaseDisk.act_eq hi _

lemma at_point (d : Built g c A I₀) (h I δ : ℝ) (x : Pt) :
    point d h I δ x = (1,h*x.1,x.2,zed d h I δ x.1) := rfl

lemma free_eq (d : Built g c A I₀) (h I δ : ℝ) (x : Pt) :
    free d h I δ x = d.W h (1,h*x.1,x.2,zed d h I δ x.1) := rfl

lemma free_zero (d : Built g c A I₀) (h : ℝ) (x : Pt) :
    free d h 0 0 x = d.W h (1,h*x.1,x.2,0) := by rw [free_eq,zed_zero]

lemma jets (d : Built g c A I₀) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      |mixed (free d h I δ) i j x| ≤ C := by
  simpa only [pow_zero,mul_one] using! read_bound d (PhaseWindow.actualW d) i j

lemma decay (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y Z, action Z ≤ I₀ → ∀ s,
      |d.W h (1,y,s,Z)| ≤ C*CapSpace.weight s := by
  obtain ⟨C,hC,hb⟩ := CapSpace.rapid (position d)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he y Z hz s
  simpa only [pow_zero,mul_one] using! he _ (CapEmbed.in_zone y hz) s

lemma mom_decay (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y Z, action Z ≤ I₀ → ∀ s,
      |d.approx.momentum g h (1,y,s,Z)| ≤ C*CapSpace.weight s := by
  obtain ⟨C,hC,hb⟩ := CapSpace.rapid (conjugate d)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he y Z hz s
  simpa only [pow_zero,mul_one] using! he _ (CapEmbed.in_zone y hz) s

lemma free_reg (z : Path d h 1 I) (δ : ℝ) : ContDiff ℝ ∞ (free d h I δ) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (d.profile.smooth 0 z.pos (point_mem z δ x)).comp x (point_reg z δ).contDiffAt

lemma velocity (z : Path d h 1 I) (δ : ℝ) :
    CapField.momentum (CapField.metric d h) (free d h I δ) =
      WaveSheet.read d h I δ (d.approx.momentum g h) := by
  funext x
  have hf : DifferentiableAt ℝ (d.W h) (point d h I δ x) :=
    (d.profile.smooth 0 z.pos (point_mem z δ x)).differentiableAt (by simp)
  rw [CapField.momentum,Pi.div_apply,free,x_deriv z δ hf]
  rfl

lemma central_mom (hh : d.Valid h) (x : Pt) :
    CapField.momentum (CapField.metric d h) (free d h 0 0) x =
      d.approx.momentum g h (1,h*x.1,x.2,0) := by
  rw [velocity (center hh),WaveSheet.read,Function.comp_apply,at_point,zed_zero]

end Tangential.CapOrbit
