module
public import Proofs.WaveSpatial.Representative

/-! All mixed derivatives of the true correction are flat on each fixed width rescaled tube. -/
@[expose] public noncomputable section
namespace Tangential.WaveSpatial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam WaveEquation WaveSheet WaveTubeJets Wall.Layer

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j k : ℕ} {C B K e R : ℝ}

lemma bounded (d : Built g c A I₀) (P : ℝ) (b : Patch g) (hC : 0 < C)
    (i j : ℕ) (hp : 0 < i+j) : LocalBound (Family d P b hC) (fun f => mixed f i j) := by
  intro R hR
  obtain ⟨B,hB,hb⟩ := WaveTubeJets.estimate b hC i j hp
  obtain ⟨K,hK,hk⟩ := read_bound d (PhaseReference.truncate d 0).left i j
  refine ⟨B+B+K,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [hb,hk,local_tube d.geo hR] with h he ht hu f hf x hx
  obtain ⟨I,δ,n,z,rfl⟩ := hf
  have h₁ := zoom_smooth b hC z.firstSample
  have h₂ := zoom_smooth b hC z.secondSample
  rw [Ready.extension,mixed_sub (u:=_ - _) (h₁.sub h₂) (base_reg z.path δ),
    mixed_sub h₁ h₂,Pi.sub_apply,Pi.sub_apply]
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
    (he z.firstSample rfl _ (hu _ hx)) (he z.secondSample rfl _ (hu _ hx)))) ?_)
  simpa only [pow_zero,mul_one] using! ht I z.path.toPath δ x

def residual (d : Built g c A I₀) (h I δ : ℝ) : Field :=
  WaveParam.correction d h I δ ∘ position g h

lemma near (z : Ready d P C h I δ n) (b : Patch g) (hC : 0 < C)
    (hx : |h*x.2| < g.r₀) :
    residual d h I δ =ᶠ[𝓝 x] z.extension b hC := by
  filter_upwards [(isOpen_lt (by fun_prop : Continuous (fun x : Pt => |h*x.2|))
    continuous_const).mem_nhds hx] with p hp using (z.agree b hC hp).symm

theorem flat (d : Built g c A I₀) (hP : 0 < P) (hR : 0 < R) (i j : ℕ) :
    Flat fun e h => ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ x : Pt, |x.2| ≤ R →
        |mixed (residual d h I δ) i j x| ≤ e := by
  obtain ⟨C,hC,hc⟩ := ready d hP
  obtain ⟨b⟩ := patch_exists d.geo
  have hi := interpolate (fun _ _ h => WaveSpatial.smooth h) (tiny d hP b hC)
    (bounded d P b hC) i j R hR
  intro m hm
  obtain ⟨B,hB,hb⟩ := hi m hm
  refine ⟨B,hB,Wall.small_iff.mpr ?_⟩
  filter_upwards [hc,local_tube d.geo hR,Wall.small_iff.mp hb] with h hz ht hu n I hr δ hδ x hx
  have z := hz n I hr δ hδ
  rw [(mixed_near (near z b hC (ht _ hx)) i j).eq_of_nhds]
  exact hu _ ⟨I,δ,n,z,rfl⟩ x hx

lemma smooth_near (hd : Data d h I n)
    (δ : ℝ) (hx : |h*x.2| < g.r₀) : ContDiffAt ℝ ∞ (residual d h I δ) x := by
  have hu := tube_inside d.geo (tube_valid d.geo (h*x.1) hx).1
  have hc : g.closed ∈ 𝓝 (position g h x) :=
    mem_of_superset (d.geo.isOpen.mem_nhds hu) subset_closure
  exact ((hd.smooth δ).1.contDiffAt hc).comp x
    (d.geo.frame.tube_smooth.comp (f:=fun y : Pt => (h*y.1,h*y.2)) (by fun_prop)).contDiffAt

end Tangential.WaveSpatial
