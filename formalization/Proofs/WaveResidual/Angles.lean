module
public import Proofs.WaveResidual.Residual

/-! All phase jets are obtained by iteration of the angular vector field on the disk. -/
@[expose] public noncomputable section
namespace Tangential.WaveResidual
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {φ : Profile} {Φ : ℝ → Profile}


def spin (Φ : ℝ → Profile) (i : ℕ) := angleD^[i] Φ

lemma rapid (hg : g.Admissible) (hφ : Rapid (PhaseWindow.window I₀) n Φ) (i : ℕ) :
    Rapid (PhaseWindow.window I₀) n (spin Φ i) := by
  induction i with
  | zero => exact hφ
  | succ i ih =>
    rw [spin,Function.iterate_succ_apply']
    exact angle_rapid hg ih

lemma angle_deriv (d : Built g c A I₀) (h I δ : ℝ) (x : Pt)
    (hf : DifferentiableAt ℝ φ (track d h I δ x)) :
    HasDerivAt (fun t => φ (track d h I t x)) (angular φ (track d h I δ x)) δ := by
  have ht := (CylColumns.polar_deriv I (d.approx.tPath h 1 I x.1 + δ)).scomp δ
    ((hasDerivAt_id' δ).const_add (d.approx.tPath h 1 I x.1))
  rw [one_smul] at ht
  have hu : HasDerivAt (fun t => track d h I t x)
      (0,0,0,rot (polar I (d.approx.tPath h 1 I x.1 + δ))) δ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk ht))
  exact hf.hasFDerivAt.comp_hasDerivAt δ hu

lemma evaluate (d : Built g c A I₀) (hφ : Rapid (PhaseWindow.window I₀) n Φ) (i : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → ∀ x : Pt,
      iteratedDeriv i (fun t => Φ h (track d h I t x)) =
        fun t => spin Φ i h (track d h I t x) := by
  induction i with
  | zero => exact Eventually.of_forall fun _ _ _ _ _ => by rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    filter_upwards [ih,(rapid d.geo hφ i).reg] with h he hr I n z x
    rw [iteratedDeriv_succ,he I n z x,spin,spin,Function.iterate_succ_apply']
    funext δ
    exact (angle_deriv d h I δ x ((hr _ (track_mem z δ x)).differentiableAt (by simp))).deriv

lemma evaluate_bound (d : Built g c A I₀) (hφ : Rapid (PhaseWindow.window I₀) n Φ) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n', Circuit d h 1 I n' → ∀ x δ,
      |iteratedDeriv i (fun t => Φ h (track d h I t x)) δ| ≤ C*h^n := by
  obtain ⟨C,hC,hb⟩ := (rapid d.geo hφ i).base 0
  refine ⟨C,hC,?_⟩
  filter_upwards [evaluate d hφ i,hb] with h he hv I n' z x δ
  rw [he I n' z x]
  simpa only [weight,zero_mul,Real.exp_zero,one_mul] using! hv _ (track_mem z δ x)

theorem flat (d : Built g c A I₀) (i : ℕ) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → ∀ δ x, |phaseJet (defect d h I) i δ x| ≤ e := by
  apply real_orders (fun {_ _ _} hab hh I n z δ x => (hh I n z δ x).trans hab)
  intro m
  obtain ⟨C,hC,hb⟩ := evaluate_bound d (PhaseReference.flat_error d m) i
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [hb,regular d] with h hu hr I n z δ x
  have hh := z.pos
  have hn : |iteratedDeriv i (fun _ : ℝ => (0:ℝ)) δ| ≤ C*h^m := by
    have ht (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
      induction j with
      | zero => rw [iteratedDeriv_zero]
      | succ j ih => rw [iteratedDeriv_succ,ih]; ext; simp
    rw [ht,abs_zero]
    positivity
  rw [phaseJet]
  by_cases hx : x ∈ zone g
  · obtain ⟨y,hy,rfl⟩ := ReflectLift.coordinates (h:=h) ⟨d.geo,z.pos⟩ hx
    rcases lt_or_ge |√h*y.2| 1 with hi|hi
    · simp_rw [inner z hr _ hy hi]
      exact hu I n z y δ
    simp_rw [outside z _ hy hi]
    exact hn
  simp_rw [off_zone z _ hx]
  exact hn

end Tangential.WaveResidual
