module
public import Proofs.WaveSpatial.Correction

/-! Subtracting the reference and the leading nonlinear profile in rescaled coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveSpatial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam WaveEquation WaveSheet WaveTubeJets Wall.Layer

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j k : ℕ} {C B K e R : ℝ}

def rootError (d : Built g c A I₀) : ℝ → Profile :=
  PhaseReference.cut d - fun _ => d.coeff.W 0

def remainder (d : Built g c A I₀) (h I δ : ℝ) : Field :=
  WaveSheet.read d h I δ (rootError d h) - WaveSheet.read d h 0 0 (rootError d h)

lemma smooth_read (z : Path d h 1 I) (δ : ℝ) :
    ContDiff ℝ ∞ (WaveSheet.read d h I δ (rootError d h)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ContDiffAt.comp x ?_ (point_reg z δ).contDiffAt
  have hp := point_mem z δ x
  have hm : ContDiffAt ℝ ∞ (PhaseReference.cut d h) (point d h I δ x) :=
    (d.inner.1.contDiffAt.comp _ (by fun_prop :
      ContDiffAt ℝ ∞ (fun p : WPoint => √h*p.2.2.1) _)).mul (d.profile.smooth 0 z.pos hp)
  exact hm.sub (d.profile.reg 0 _ hp)

lemma remainder_reg (z : Path d h 1 I) (δ : ℝ) :
    ContDiff ℝ ∞ (remainder d h I δ) :=
  (smooth_read z δ).sub (smooth_read (path_zero z) 0)

lemma remainder_bound (d : Built g c A I₀) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      |mixed (remainder d h I δ) i j x| ≤ C*h*√(2*I) := by
  obtain ⟨C,hC,hb⟩ := centered d (PhaseReference.difference d) i j
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h ht I z δ x
  rw [remainder,mixed_sub (smooth_read z δ) (smooth_read (path_zero z) 0),Pi.sub_apply]
  simpa only [pow_one] using! ht I z δ x

lemma leading (z : Path d h 1 I) (δ : ℝ) (x : Pt) :
    d.coeff.W 0 (point d h I δ x) = twoThirds (g.κ (h*x.1)) *
      c.F (g.jy (h*x.1) I) (third (g.κ (h*x.1))*x.2,phase d h 1 I δ x.1) := by
  have he := d.coeff.leading d.act d.geo d.range.2 z.slope (h*x.1) x.2
    (phase d h 1 I δ x.1) z.act
  rw [Geometry.Wpath,d.geo.path_one] at he
  exact he

lemma leading_zero (d : Built g c A I₀) (h : ℝ) (x : Pt) :
    d.coeff.W 0 (point d h 0 0 x) =
      twoThirds (g.κ (h*x.1)) * c.w₀ (third (g.κ (h*x.1))*x.2) := by
  simp only [point,Approximation.longPoint,polar,mul_zero,sqrt_zero,zero_smul]
  exact PhaseReference.leading d (h*x.1,x.2)

lemma correction_eq (z : Circuit d h 1 I n) (δ : ℝ) (hx : |h*x.2| < g.r₀) :
    dilate ((waves d).correction g c h n I δ) h x =
      residual d h I δ x + remainder d h I δ x := by
  have hr : remainder d h I δ x =
      (base d h I δ x - d.coeff.W 0 (point d h I δ x)) -
      (base d h 0 0 x - d.coeff.W 0 (point d h 0 0 x)) := rfl
  rw [hr,leading z.toPath,leading_zero,base_eq z δ hx,reference_eq z.valid hx]
  have hs : g.S h (h*x.1) (h*x.2) = third (g.κ (h*x.1))*x.2 := by
    rw [Geometry.S,mul_div_assoc,mul_div_cancel_left₀ _ z.pos.ne']
  change (corrected d h I δ - d.approx.ref h) (position g h x) -
    twoThirds (g.κ (h*x.1)) * (c.F (g.jy (h*x.1) I)
      (g.S h (h*x.1) (h*x.2),phase d h 1 I δ x.1) - c.w₀ (g.S h (h*x.1) (h*x.2))) = _
  rw [hs,Pi.sub_apply,corrected,Pi.add_apply,residual,Function.comp_apply]
  ring

end Tangential.WaveSpatial
