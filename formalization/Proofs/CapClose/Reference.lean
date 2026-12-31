module
public import Proofs.CapOrbit.Equation

/-! Uniform physical size from the frozen reference neighborhood, including points outside the tube. -/
@[expose] public noncomputable section
namespace Tangential.CapClose
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall CapField CapOrbit CapDrift CapSpace WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

def near (d : Built g c A I₀) (h : ℝ) (f : Field) (η : ℝ) :=
  g.supNorm (f - d.approx.ref h) ≤ η

lemma ref_smooth (hh : d.Valid h) : ContDiff ℝ ∞ (d.approx.ref h) :=
  (PhaseReference.reference_test d hh).1

lemma near.bound (he : near d h f e) (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    g.Size (f - d.approx.ref h) e :=
  by
    intro x hx
    have hc := (hf.sub (ref_smooth hh).contDiffOn).continuousOn.abs
    apply le_trans _ he
    exact le_csSup (d.geo.compact.image_of_continuousOn hc).bddAbove
      ⟨x,hx,rfl⟩

lemma ref_bound (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, |d.approx.ref h x| ≤ C := by
  obtain ⟨C,hC,hc⟩ := CapOrbit.decay d
  obtain ⟨D,hD,hd⟩ := cut_bound d.inner
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [hc,d.valid] with h ht hh x
  by_cases hx : x ∈ TubeMeasure.zone g
  · rw [← TubeMeasure.Tube.image ⟨d.geo,hh.1⟩] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    rw [PhaseReference.read d hh.1 (TubeMeasure.panel_subset hp),Built.sheet,abs_mul]
    have he := ht p.1 0 (PhaseDisk.act_zero.trans_le d.range.1.le) p.2
    exact mul_le_mul (hd _) (he.trans (mul_le_of_le_one_right hC.le (CylSize.env_small _)))
      (abs_nonneg _) hD.le
  rw [image_eq_zero_of_notMem_tsupport (PhaseReference.off_tube d hh hx),abs_zero]
  positivity

lemma common (d : Built g c A I₀) (hb : 0 < B) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I₁ ε η, η ≤ 1 → ∀ u,
      d.approx.CloseSection g A I₁ B ε η h u → Bounded g A D h (deficit A h u) := by
  obtain ⟨C,hC,hc⟩ := ref_bound d
  refine ⟨B+1+C,by positivity,?_⟩
  filter_upwards [hc,d.valid,upper_sol d] with h ht hh ha I₁ ε η hη u hu
  rcases hu with ⟨hu,_⟩|⟨hu,he⟩
  · exact ⟨u,⟨hu.1,fun x hx => (hu.2 x hx).trans (by linarith)⟩,rfl⟩
  have hf : ContDiffOn ℝ ∞ (deficit A h u) g.closed := by
    rw [deficit_eq]
    exact ((ha.smooth d.geo).sub (hu.smooth d.geo)).const_smul (h⁻¹)
  have hn : near d h (deficit A h u) η := he
  refine ⟨u,⟨hu,fun x hx => ?_⟩,rfl⟩
  have hy := hn.bound hh hf x hx
  rw [Pi.sub_apply] at hy
  exact (abs_sub_abs_le_abs_sub _ _).trans hy |> sub_le_iff_le_add.mp |>.trans
    (add_le_add (by linarith) (ht x))

lemma inner (hh : d.Valid h) (hx : |√h*x.2| < 1/3) :
    d.approx.ref h (WaveSpatial.position g h x) = free d h 0 0 x := by
  have hp := inside hh (hx.le.trans (by norm_num))
  rw [WaveSpatial.position,PhaseReference.on_tube d hh.1 hp,mul_div_cancel_left₀ _ hh.1.ne',
    Built.sheet,d.inner.2.1 _ hx.le,one_mul,free_zero]

end Tangential.CapClose
