module
public import Proofs.CapField.Decay

/-! The original physical PDE yields the exact divergence law wherever the cutoff is one. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

open TubeMeasure

def slow (h : ℝ) (x : Pt) : Pt := (h*x.1,x.2)

lemma time_change (h : ℝ) (f : Field) (x : Pt) :
    dx (f ∘ slow h) x = h*dx f (slow h x) :=
  deriv_comp_mul_left h (fun z => f (z,x.2)) x.1

lemma normal_change (h : ℝ) (f : Field) (x : Pt) :
    dy (f ∘ slow h) x = dy f (slow h x) := rfl

lemma metric_near (d : Built g c A I₀) (hx : |√h*x.2| < 1) :
    metric d h =ᶠ[𝓝 x] factor g h ∘ slow h := by
  filter_upwards [PhaseReference.interior hx] with y hy
  exact PhaseReference.metric d (x:=slow h y) hy

lemma state_eq (d : Built g c A I₀) (hx : |√h*x.2| < 1) :
    state d h x = g.Bh A h (chart g h (slow h x)) :=
  PhaseReference.state d (x:=slow h x) hx

lemma transport (d : Built g c A I₀) (hx : |√h*x.2| < 1) (he : u =ᶠ[𝓝 x] v ∘ slow h) :
    dx (momentum (metric d h) u) x = h*dx (PhaseReference.transport g h v) (slow h x) ∧
    dy (normal (metric d h) u) x = dy (factor g h * dy v) (slow h x) := by
  have ht : momentum (metric d h) u =ᶠ[𝓝 x] PhaseReference.transport g h v ∘ slow h := by
    filter_upwards [TubeLap.dx_congr he,metric_near d hx] with y hv hm
    rw [momentum,Pi.div_apply,hv,hm,time_change,div_eq_inv_mul]
    rfl
  have hn : normal (metric d h) u =ᶠ[𝓝 x] (factor g h * dy v) ∘ slow h := by
    filter_upwards [TubeLap.dy_congr he,metric_near d hx] with y hv hm
    rw [normal,Pi.mul_apply,hm,hv,normal_change]
    rfl
  exact ⟨(TubeLap.dx_congr ht).eq_of_nhds.trans (time_change ..),
    (TubeLap.dy_congr hn).eq_of_nhds.trans (normal_change ..)⟩

lemma physical (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) (hp : g.DeficitSolution A h f)
    (hx : |√h*x.2| < 1/3) :
    force (metric d h) (state d h) (value d h f) x = 0 := by
  have hs := hx.trans (show (1:ℝ)/3 < 1 by norm_num)
  have hr := inside hh hs.le
  have hc : slow h x ∈ cover g h := hr
  obtain ⟨b⟩ := patch_exists d.geo
  let w := b.φ*f
  let v := w ∘ chart g h
  have hw : ContDiff ℝ ∞ w := (b.mul_smooth hf).smooth
  have hv : ContDiff ℝ ∞ v := hw.comp (chart_smooth d.geo _)
  have he : w =ᶠ[𝓝 (WaveSpatial.position g h x)] f :=
    b.identity f (b.band (tube_valid d.geo (h*x.1) hr).1)
  have ht : value d h f =ᶠ[𝓝 x] v ∘ slow h := by
    apply (before d hx f).trans
    have hz : Continuous (WaveSpatial.position g h) :=
      d.geo.frame.tube_smooth.continuous.comp (f:=fun z : Pt => (h*z.1,h*z.2)) (by fun_prop)
    exact he.symm.comp_tendsto (hz.tendsto x)
  have hz : g.residual A h w (chart g h (slow h x)) = 0 := by
    change g.residual A h w (WaveSpatial.position g h x) = 0
    rw [Geometry.residual,lap,Pi.add_apply,(TubeLap.dx_congr (TubeLap.dx_congr he)).eq_of_nhds,
      (TubeLap.dy_congr (TubeLap.dy_congr he)).eq_of_nhds,he.eq_of_nhds]
    exact hp.2.2.2 _ (loc d.geo hr)
  rw [PhaseReference.physical d.geo hv hw hc (fun _ _ => rfl)] at hz
  obtain ⟨hx',hy'⟩ := transport d hs ht
  rw [force,Pi.sub_apply,Pi.sub_apply,hx',hy',Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.mul_apply,Pi.mul_apply,ht.eq_of_nhds,state_eq d hs,(metric_near d hs).eq_of_nhds]
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (factor_pos d.geo hc).ne')

lemma vanished (d : Built g c A I₀) (hx : 1/2 < |√h*x.2|) (f : Field) :
    force (metric d h) (state d h) (value d h f) x = 0 := by
  have he := after d hx f
  have hp : momentum (metric d h) (value d h f) =ᶠ[𝓝 x] (0:Field) := by
    filter_upwards [TubeLap.dx_congr he] with y hy
    simp [momentum,hy]
  have hn : normal (metric d h) (value d h f) =ᶠ[𝓝 x] (0:Field) := by
    filter_upwards [TubeLap.dy_congr he] with y hy
    simp [normal,hy]
  simp [force,he.eq_of_nhds,(TubeLap.dx_congr hp).eq_of_nhds,(TubeLap.dy_congr hn).eq_of_nhds]

end Tangential.CapField
