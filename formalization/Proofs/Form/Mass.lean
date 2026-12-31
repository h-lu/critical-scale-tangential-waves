module
public import Proofs.Form.Weight

/-! Positivity of the mass and integrability of the full potential energy. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {t : Option ℝ} {U f g : Field} {v : Jet} {S : Set Pt}

lemma region_open (t : Option ℝ) : IsOpen (region t) := by
  cases t with
  | none => exact isOpen_univ
  | some T => exact continuous_snd.isOpen_preimage _ isOpen_Ioo

lemma Allowed.volume_pos (h : Allowed t f) : 0 < volume (region t) := by
  refine (region_open t).measure_pos volume ?_
  cases t with
  | none => exact univ_nonempty
  | some T =>
    obtain ⟨s,hs⟩ := exists_between h.1
    exact ⟨(0,s),hs⟩

lemma SquareJet.integrable_mass (h : SquareJet S v) : IntegrableOn (fun x => v.1 x ^ 2) S :=
  h.1.integrable_sq

lemma CellForm.int_mass (h : CellForm t v) :
    IntegrableOn (fun x => v.1 x ^ 2) (region t) := h.2.1.1.integrable_mass

lemma positive_mass (h : CellForm t v) (ha : Allowed t f) (hp : ∀ x, 0 < v.1 x) :
    0 < cellMass t v := by
  have he : Function.support (fun x => v.1 x ^ 2) = univ :=
    eq_univ_of_forall (fun x => (sq_pos_of_pos (hp x)).ne')
  rw [cellMass,sqMass,integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) h.int_mass,
    he,Measure.restrict_apply_univ]
  exact ha.volume_pos

lemma Confined.int_potential (h : Confined S v) (hu : Continuous U)
    {B : ℝ} (hb : ∀ x, |U x| ≤ |x.1|+B) :
    IntegrableOn (fun x => U x * v.1 x^2) S := by
  have hi := h.1.integrable_mass
  apply (h.2.add (hi.const_mul B)).mono'
    (hu.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with x
  simp only [Real.norm_eq_abs,Pi.mul_apply,Pi.add_apply,abs_mul,abs_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)).trans_eq (add_mul _ _ _)

lemma Matched.growth (hu : Matched U) : ∃ B, ∀ x, |U x| ≤ |x.1|+B := by
  obtain ⟨B,hB⟩ := hu.2.2
  refine ⟨B,fun x => abs_le.mpr ?_⟩
  constructor <;> linarith [(abs_le.mp (hB x trivial)).1,(abs_le.mp (hB x trivial)).2,
    abs_nonneg x.1]

def density (U : Field) (v : Jet) : Field :=
  fun x => 1 * (v.2.1 x ^ 2 + v.2.2 x ^ 2) + 2 * U x * v.1 x ^ 2

lemma q_eq (t : Option ℝ) (U : Field) (v : Jet) :
    cellQ t U v = ∫ x in region t, density U v x := rfl

lemma Confined.int_density (h : Confined S v) (hu : Matched U) :
    IntegrableOn (density U v) S := by
  obtain ⟨B,hB⟩ := hu.growth
  have hp := h.int_potential hu.1.continuous hB
  unfold density
  simp only [one_mul,mul_assoc]
  exact (h.1.2.1.integrable_sq.add h.1.2.2.integrable_sq).add (hp.const_mul 2)

lemma CellForm.int_density (h : CellForm t v) (hu : Matched U) :
    IntegrableOn (density U v) (region t) := h.2.1.int_density hu

theorem upper_nonnegative {V : Line} (hV : IsUpper V) (t : Option ℝ) (v : Jet) :
    0 ≤ cellQ t (liftLine V) v := by
  rw [q_eq]
  apply integral_nonneg
  intro x
  unfold density liftLine
  have := hV.pos x.1
  positivity

end Tangential

