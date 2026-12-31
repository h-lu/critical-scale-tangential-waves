module
public import Proofs.GrowingAxis.Rate
public import Proofs.Normal.Commute
public import Proofs.Inertia.Sections

/-! Local form representatives and integration by parts over the entire normal axis. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

def band (T : ℝ) := {x : Pt | |x.2| < T}
def OnStrips (f : Field) := ∀ T : ℝ, 0 < T → MemLp f 2 (volume.restrict (band T))

variable {u : Jet} {f g φ : Field} {T : ℝ} {K : Set Pt}

lemma band_prod (T : ℝ) : volume.restrict (band T) =
    (volume : Measure ℝ).prod (volume.restrict (Ioo (-T) T)) := by
  have h : band T = (univ : Set ℝ) ×ˢ Ioo (-T) T := by
    ext x
    simp [band,abs_lt]
  rw [h]
  change (volume.prod volume).restrict _ = _
  rw [← Measure.prod_restrict,Measure.restrict_univ]

lemma within_band (h : IsCompact K) : ∃ T > 0, K ⊆ band T := by
  obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨|B|+1,by positivity,fun x hx => ?_⟩
  change |x.2| < _
  simpa only [Real.norm_eq_abs] using
    ((hB x hx).trans (le_abs_self _)).trans_lt (lt_add_one _)

lemma OnStrips.compact (h : OnStrips f) : localL2 f := by
  intro S hS
  obtain ⟨T,hT,hs⟩ := within_band hS
  exact (h T hT).mono_measure (Measure.restrict_mono hs le_rfl)

lemma OnStrips.loc (h : OnStrips f) : LocallyIntegrableOn f univ := by
  apply LocallyIntegrable.locallyIntegrableOn
  apply locallyIntegrable_iff.mpr
  intro S hS
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top (μ:=volume)⟩
  exact (h.compact S hS).integrable (by norm_num)

lemma OnStrips.slices (h : OnStrips f) : Inertia.Slices f := by
  have ha (n : ℕ) : ∀ᵐ z : ℝ, z ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) →
      MemLp (fun s => f (s,z)) 2 volume := by
    have hi := h (n+1) (by positivity)
    rw [band_prod] at hi
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi.aestronglyMeasurable.prodMk_right,hi.integrable_sq.prod_left_ae] with z hm hs
    exact (memLp_two_iff_integrable_sq hm).mpr hs
  filter_upwards [ae_all_iff.mpr ha] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt |z|
  exact hz n (abs_lt.mp (hn.trans (lt_add_one _)))

lemma val (h : localForm u) : OnStrips u.1 := fun T ht => (h T ht).2.1.1
lemma fst (h : localForm u) : OnStrips u.2.1 := fun T ht => (h T ht).2.1.2.1
lemma snd (h : localForm u) : OnStrips u.2.2 := fun T ht => (h T ht).2.1.2.2

lemma test_integral (h : testOn K φ) (f : Field) :
    (∫ p in K, f p * φ p) = ∫ p, f p * φ p :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport (fun hh => hp (h.2.2 hh))))

lemma weak (h : localForm u) : WeakJet univ u := by
  refine ⟨(val h).loc,(fst h).loc,(snd h).loc,fun φ hφ => ?_⟩
  obtain ⟨T,ht,hs⟩ := within_band hφ.2.1
  have hh : testOn (band T) φ := ⟨hφ.1,hφ.2.1,hs⟩
  have hj : StripTest (band T) u := h T ht
  have he := hj.1.2.2.2 φ hh
  rw [test_integral hh,test_integral hh,test_integral (Wall.Flat.test_dx hh),
    test_integral (Wall.Flat.test_dy hh)] at he
  simpa only [Measure.restrict_univ] using he

lemma OnStrips.mul_int (h : OnStrips f) (hg : MemLp g 2) (hs : ∃ T > 0, ∀ p ∉ band T, g p = 0) :
    Integrable (f*g) := by
  obtain ⟨T,hT,hg'⟩ := hs
  have hh : (band T).indicator (f*g) = f*g :=
    indicator_eq_self.mpr (fun {p} hp => Classical.byContradiction fun hn => hp (mul_eq_zero_of_right _ (hg' p hn)))
  rw [← hh]
  have hi : IntegrableOn (f*g) (band T) := (h T hT).integrable_mul (hg.restrict _)
  exact hi.integrable_indicator (measurableSet_lt continuous_snd.abs.measurable measurable_const)

end Tangential.GrowingWeak

