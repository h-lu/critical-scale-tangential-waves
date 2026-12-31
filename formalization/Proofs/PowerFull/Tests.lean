module
public import Proofs.PowerFull.Residual

/-! From coercivity to a uniform bound on the value and both derivatives of a test. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

open PowerForm ModeWeak
variable {W : Field}


open PowerSpace

lemma value (f : Field) (p : Pt) : |f p| ≤ envelope f p := by
  unfold envelope
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))

lemma nonneg (f : Field) (p : Pt) : 0 ≤ envelope f p := (abs_nonneg _).trans (value f p)

lemma normal (f : Field) (p : Pt) : |dx f p| ≤ envelope f p := by
  unfold envelope
  exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))

lemma tangent (f : Field) (p : Pt) : |dy f p| ≤ envelope f p :=
  le_add_of_nonneg_left (by positivity)

lemma norm_bound (v : PowerForm.D) : Bound volume v.val (length mass v) := by
  rw [length,mass_diag,sqMass,Measure.restrict_univ]
  exact exact_bound (l2 v)

lemma norm_of_bound {v : PowerForm.D} (h : Bound volume v.val B) : length mass v ≤ B := by
  rw [length,mass_diag,sqMass,Measure.restrict_univ]
  exact Real.sqrt_le_iff.mpr ⟨h.pos,h.diag⟩

def testCost (ρ : ℝ) := 1+2/ρ

lemma test_bound (b : Model c W R ρ k d) (v : PowerForm.D) :
    Bound volume (envelope v) (testCost ρ * length b.A v) := by
  have h := b.pos
  have hx : length mass (xMap v) ≤ length b.A v / ρ := by
    rw [le_div_iff₀ h,mul_comm]
    exact b.norm_x v
  have hy : length mass (yMap v) ≤ length b.A v / ρ := by
    rw [le_div_iff₀ h,mul_comm]
    exact b.norm_y v
  refine ((((norm_bound v).weaken (b.norm v)).abs.add
    ((norm_bound _).weaken hx).abs).add ((norm_bound _).weaken hy).abs).weaken ?_
  exact le_of_eq (by unfold testCost; ring)

lemma cut_bound (hq : Guard ρ T M q) (hf : ContDiff ℝ ∞ f)
    (h : Bound (volume.restrict (box ρ T)) (envelope f) B) :
    length mass (cut hq hf) ≤ B := by
  let v := cut hq hf
  have he : ∀ p ∉ box ρ T, v.val p ^ 2 = 0 := by
    intro p hp
    by_cases hx : p.1 ∈ span ρ T
    · have hy : p.2 ∉ span ρ T := fun hy => hp ⟨hx,hy⟩
      simp [v,cut_apply,tensor,(hq.off _ hy).self_of_nhds]
    simp [v,cut_apply,tensor,(hq.off _ hx).self_of_nhds]
  change length mass v ≤ B
  rw [length,mass_diag,sqMass,Measure.restrict_univ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine Real.sqrt_le_iff.mpr ⟨h.pos,(h.mono (smooth v).continuous.aestronglyMeasurable ?_).diag⟩
  filter_upwards with p
  rw [abs_of_nonneg (nonneg f p),show v.val p = tensor q q p * f p from rfl,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mask hq p)).trans (value f p)

end Tangential.PowerFull
