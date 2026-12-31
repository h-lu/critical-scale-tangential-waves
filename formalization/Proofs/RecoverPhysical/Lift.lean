module
public import Proofs.RecoverPhysical.Strip

/-! Restoring the physical solution uniformly across the taper and outside the tubular chart. -/
@[expose] public noncomputable section
namespace Tangential.RecoverPhysical
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam RecoverOrbit CapField WaveTrial TubeMeasure 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma cut_error (hh : d.Valid h) (hf : Tail g h e f) (he : 0 ≤ e)
    (hx : |h*x.2| < g.r₀) (hk : |cut d h x| ≤ K) :
    |raw g h f x - cut d h x * value d h f x| ≤ (1+K^2)*e := by
  rcases le_or_gt |√h*x.2| (1/3) with hi|hi
  · have hu : cut d h x = 1 := d.inner.2.1 _ hi
    rw [CapField.value,Pi.mul_apply,hu,one_mul,one_mul,sub_self,abs_zero]
    positivity
  have hp := hh.1
  have ht : √h/3 ≤ g.distCurve (WaveSpatial.position g h x) := by
    rw [WaveSpatial.position,(TubeMeasure.facts d.geo hx.le).2.1,abs_mul,abs_of_pos hp]
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hi
    nlinarith only [mul_le_mul_of_nonneg_left hi.le (sqrt_nonneg h),
      congrArg (fun r : ℝ => r*|x.2|) (Real.sq_sqrt hp.le)]
  have hb : |raw g h f x| ≤ e := hf _ (subset_closure (loc d.geo hx)) ht
  rw [CapField.value,Pi.mul_apply,← mul_assoc,← sq,← one_sub_mul,abs_mul]
  apply mul_le_mul _ hb (abs_nonneg _) (by positivity)
  apply (abs_sub ..).trans
  rw [abs_one,abs_pow]
  gcongr

lemma physical (hh : d.Valid h) (hf : Tail g h e f) (he : 0 ≤ e)
    (hv : Lifted d h I δ v) (hk : ∀ s, |d.χ s| ≤ K) (hK : 0 < K) (hb : 0 ≤ B)
    (hw : ∀ x : Pt, |x.1| ≤ g.ell/h → |value d h f x - free d h I δ x| ≤ B) :
    g.Size (f-v) ((1+K^2)*e+K*B) := by
  intro x hx
  rw [Pi.sub_apply]
  by_cases hz : x ∈ zone g
  · obtain ⟨p,hp,hr,rfl⟩ := coordinates d hh.1 hz
    rw [hv.1 p hr]
    have ht : |cut d h p| ≤ K := hk _
    apply (abs_sub_le _ (cut d h p * value d h f p) _).trans
    rw [← mul_sub,abs_mul]
    exact add_le_add (cut_error hh hf he hr ht) (mul_le_mul ht (hw p hp) (abs_nonneg _) hK.le)
  rw [hv.2 x hz,sub_zero]
  have hd : g.r₀ ≤ g.distCurve x := le_of_not_gt hz
  exact (hf x hx (le_trans (by linarith only [hh.2.2.1,sqrt_nonneg h]) hd)).trans
    (le_add_of_le_of_nonneg (le_mul_of_one_le_left he (by linarith only [sq_nonneg K])) (by positivity))

theorem trial_close (w : Selection d I₁ I₂ B) (hl : g.Localization c A) (hb : I₂ < I₀)
    (hp : 0 < P) :
    AllOrders fun e h => ∀ u, near w h u → h^P ≤ initial w h u →
      ∃ n I, (waves d).Root g I₀ (P+1) h n I ∧ |I-initial w h u| ≤ e ∧
        g.Size (deficit A h u - trial d h I (arg w h u)) e := by
  intro m hm
  obtain ⟨K,hK,hk⟩ := cut_bound d.inner
  filter_upwards [quantized w hb hp (m+1) (by positivity),tail d hl w.bound (m+1) (by positivity),
    w.uniform,d.valid,RecoverOrbit.reduce (1+K^2+K) (lt_add_one m),Wall.Jet.small_one]
      with h ht he hw hv hs hh u hu hi
  obtain ⟨n,I,hn,hI,hf⟩ := ht u hu hi
  have ha := (Real.rpow_pos_of_pos hv.1 (m+1)).le
  have hc : Circuit d h 1 I n := WaveTrial.circuit hv hn
  rw [add_mul (1+K^2)] at hs
  refine ⟨n,I,hn,hI.trans (Real.rpow_le_rpow_of_exponent_ge hv.1 hh.2 (lt_add_one m).le),?_⟩
  exact fun x hx => (physical hv (he _ (hw u hu).1) ha (trial_lift hc _) hk hK ha hf x hx).trans hs

end Tangential.RecoverPhysical
