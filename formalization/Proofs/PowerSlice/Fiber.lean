module
public import Proofs.PowerFull.Rows

/-! Fubini control of normal slice norms and pointwise projection bounds. -/
@[expose] public noncomputable section
namespace Tangential.PowerSlice
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}


def fiber (g : Geometry) (ρ h : ℝ) (f : Field) : Line :=
  fun z => √(∫ s in normal g ρ h, envelope f (s,z) ^ 2)

lemma fiber_pos (g : Geometry) (ρ h : ℝ) (f : Field) (z : ℝ) : 0 ≤ fiber g ρ h f z :=
  sqrt_nonneg _

lemma fiber_bound (hf : Control g ρ h T f B) :
    Bound (volume.restrict (span ρ T)) (fiber g ρ h f) B := by
  have hi : Integrable (fun p => envelope f p ^ 2)
      ((volume.restrict (normal g ρ h)).prod (volume.restrict (span ρ T))) := by
    rw [Measure.prod_restrict]
    exact (Bound.mem hf).integrable_sq
  have he : (fun z => fiber g ρ h f z ^ 2) =
      fun z => ∫ s in normal g ρ h, envelope f (s,z) ^ 2 :=
    funext fun z => sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hj := hi.integral_prod_right
  have hc : AEStronglyMeasurable (fiber g ρ h f) (volume.restrict (span ρ T)) :=
    continuous_sqrt.comp_aestronglyMeasurable hj.aestronglyMeasurable
  refine from_square ((memLp_two_iff_integrable_sq hc).mpr (by rw [he]; exact hj)) (Bound.pos hf) ?_
  have ha := integral_prod_symm _ hi
  rw [Measure.prod_restrict] at ha
  rw [he,← ha]
  exact Bound.diag hf

def slice (f : Field) (z : ℝ) : Line := fun s => f (s,z)

lemma component (b : Tube g h) (hρ : 0 < ρ) (hf : ContDiff ℝ ∞ f) (hv : Continuous v)
    (he : ∀ p, |v p| ≤ envelope f p) (z : ℝ) :
    Bound (volume.restrict (normal g ρ h)) (slice v z) (fiber g ρ h f z) := by
  refine (exact_bound (on_fiber b hρ z (envelope_cont hf))).mono
    (hv.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
  filter_upwards with s
  exact (he (s,z)).trans (le_abs_self _)

def Inside (g : Geometry) (ρ h : ℝ) (r : Field) :=
  ∀ p : Pt, p.1 ∉ normal g ρ h → r p = 0

lemma inside (b : Reflection.Setup g h R) (hr : Cut ρ h r) : Inside g ρ h r :=
  fun p hp => hr p (fun h => hp (ReflectLift.band_in b h))

lemma read (hs : Inside g ρ h r) (v : Field) (z : ℝ) :
    proj r v z = ∫ s in normal g ρ h, slice v z s * slice r z s := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs' => by
    simp only [slice,hs (s,z) hs',mul_zero]

lemma projected (b : Tube g h) (hρ : 0 < ρ) (hf : ContDiff ℝ ∞ f) (hv : Continuous v)
    (he : ∀ p, |v p| ≤ envelope f p) (hs : Inside g ρ h r)
    (hr : Bound volume (slice r z) B) :
    |proj r v z| ≤ B * fiber g ρ h f z := by
  rw [read hs,mul_comm]
  exact (component b hρ hf hv he z).cross (hr.restrict Measure.restrict_le_self)

end Tangential.PowerSlice
