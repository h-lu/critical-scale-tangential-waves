module
public import Proofs.WaveResidual.Chart

/-! The actual nonlinear residual on the core and cutoff annulus, uniformly along the orbit. -/
@[expose] public noncomputable section
namespace Tangential.WaveResidual
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {φ : Profile} {Φ : ℝ → Profile}


open PhaseReference hiding cut


def defect (d : Built g c A I₀) (h I δ : ℝ) := g.residual A h (trial d h I δ)

def Regular (d : Built g c A I₀) (h : ℝ) :=
  ∀ p ∈ (PhaseWindow.window I₀).set h, DifferentiableAt ℝ (PhaseReference.cut d h) p ∧
    DifferentiableAt ℝ (conjugate d h) p

lemma regular (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), Regular d h := by
  filter_upwards [(truncate d 0).left.reg,(momentum d 0).left.reg] with h hu hv p hp
  exact ⟨(hu p hp).differentiableAt (by simp),(hv p hp).differentiableAt (by simp)⟩

lemma metric (d : Built g c A I₀) (I δ : ℝ) (hx : |√h*x.2| < 1) :
    d.approx.metric g h (track d h I δ x) = factor g h x :=
  PhaseReference.metric d hx

lemma normal (d : Built g c A I₀) (I δ : ℝ) (hx : |√h*x.2| < 1) :
    ds (d.approx.metric g * ds (PhaseReference.cut d)) h (track d h I δ x) =
      dy (factor g h * dy (sheet d h I δ)) x := by
  have he : ((d.approx.metric g h * ds (PhaseReference.cut d) h) ∘ track d h I δ) =ᶠ[𝓝 x]
      factor g h * dy (sheet d h I δ) := by
    filter_upwards [interior hx] with y hy
    exact congrArg (· * dy (sheet d h I δ) y) (metric d I δ hy)
  exact (TubeLap.dy_congr he).eq_of_nhds

lemma tangent (z : Circuit d h 1 I n) (hr : Regular d h) (δ : ℝ) (hx : |√h*x.2| < 1) :
    PhaseWindow.move d.K (conjugate d) h (track d h I δ x) =
      h * dx (transport g h (sheet d h I δ)) x := by
  have he : (conjugate d h ∘ track d h I δ) =ᶠ[𝓝 x] transport g h (sheet d h I δ) := by
    filter_upwards [interior hx] with y hy
    change (d.approx.metric g h (track d h I δ y))⁻¹ *
      drift h (d.K h) (PhaseReference.cut d h) (track d h I δ y) = (factor g h y)⁻¹ * (h*dx (sheet d h I δ) y)
    rw [metric d I δ hy,along z δ (hr _ (track_mem z δ y)).1]
    rfl
  exact (along z δ (hr _ (track_mem z δ x)).2).trans (congrArg (h * ·)
    (TubeLap.dx_congr he).eq_of_nhds)

lemma inner (z : Circuit d h 1 I n) (hr : Regular d h) (δ : ℝ) (hx : x ∈ cover g h)
    (hi : |√h*x.2| < 1) :
    defect d h I δ (chart g h x) = error d h (track d h I δ x) := by
  have ha : d.approx.extendedB g c A h (track d h I δ x) = g.Bh A h (chart g h x) :=
    PhaseReference.state d hi
  rw [defect,physical d.geo (sheet_reg z δ) (WaveTrial.test z δ).1 hx
    (fun _ hp => lifted z δ hp)]
  simp only [error,PhaseReference.defect,equation,reaction,Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,metric d I δ hi,ha,normal d I δ hi,tangent z hr δ hi]
  rfl

lemma outside (z : Circuit d h 1 I n) (δ : ℝ) (hx : x ∈ cover g h)
    (hi : 1 ≤ |√h*x.2|) : defect d h I δ (chart g h x) = 0 := by
  have he : sheet d h I δ =ᶠ[𝓝 x] (0 : Field) := by
    have hh : (1:ℝ)/2 < |√h*x.2| := lt_of_lt_of_le (by norm_num) hi
    filter_upwards [(show ContinuousAt (fun y : Pt => |√h*y.2|) x by fun_prop).eventually
      (lt_mem_nhds hh)] with y hy
    change d.χ (√h*y.2) * _ = 0
    rw [PhaseSeries.vanishes d.inner (le_of_lt hy),zero_mul]
  have ht : transport g h (sheet d h I δ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [TubeLap.dx_congr he] with y hy
    rw [transport,hy]; simp [dx]
  have hn : factor g h * dy (sheet d h I δ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [TubeLap.dy_congr he] with y hy
    rw [Pi.mul_apply,hy]; simp [dy]
  rw [defect,physical d.geo (sheet_reg z δ) (WaveTrial.test z δ).1 hx
    (fun _ hp => lifted z δ hp),he.eq_of_nhds,(TubeLap.dx_congr ht).eq_of_nhds,
    (TubeLap.dy_congr hn).eq_of_nhds]
  simp [dx,dy]

lemma off_zone (z : Circuit d h 1 I n) (δ : ℝ) (hx : x ∉ zone g) :
    defect d h I δ x = 0 :=
  zero_residual ((WaveTrial.compact z δ).vanish ⟨d.geo,z.pos⟩ z.valid.2.2.1 hx)

end Tangential.WaveResidual
