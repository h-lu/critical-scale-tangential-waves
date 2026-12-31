module
public import Proofs.Sections.Flux

/-! Diagonal and crossed products on two copies of the quadrant.
The order flag allows the identical flux test in either copy. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev Quad := Pt × Pt
abbrev Four := Quad → ℝ
def box (S : Set ℝ) : Set Pt := Ioi 0 ×ˢ interior S
def vol (S : Set ℝ) := (volume : Measure Pt).restrict (box S)
def vol₂ (S : Set ℝ) := (vol S).prod (vol S)

def P (u v : Field) (z : Quad) := u z.1 * v z.2
def Q (u v : Field) (z : Quad) := u (z.1.1,z.2.2) * v (z.2.1,z.1.2)

def precedes (i : Bool) (s t : ℝ) := if i then s < t else t < s
def ordered (i : Bool) : Set Quad :=
  {z | precedes i z.1.1 z.2.1 ∧ precedes i z.1.2 z.2.2}
def mask (u : Field) (i : Bool) : Four :=
  (ordered i).indicator (fun z => weight (P u u z) (Q u u z))
def B (u v : Field) (r : Bool) : Four :=
  fun z => P u u z * (if r then Q v u z else Q u v z) - Q u u z * P v u z
def test (u v : Field) (r i : Bool) : Four := mask u i * B u v r

structure SummableField (S : Set ℝ) (u : Field) : Prop where
  cont : Continuous u
  bdd : BoundedField u
  int : Integrable u (vol S)

structure Profile (S : Set ℝ) (u : Field) : Prop where
  span : Ray S
  axial : Axial u
  nonneg : ∀ s : ℝ, 0 ≤ s → ∀ t ∈ S, 0 ≤ u (s,t)
  pos : ∀ x ∈ box S, 0 < u x
  ends : ∀ t ∈ S, t ∉ interior S → (∀ s, u (s,t) = 0) ∨ (∀ s, dy u (s,t) = 0)
  u0 : SummableField S u
  x1 : SummableField S (dx u)
  y1 : SummableField S (dy u)
  x2 : SummableField S (dx (dx u))
  y2 : SummableField S (dy (dy u))

variable {S : Set ℝ} {u v : Field}

lemma open_box : IsOpen (box S) := isOpen_Ioi.prod isOpen_interior

lemma open_ordered (i : Bool) : IsOpen (ordered i) := by
  cases i <;> simp only [ordered,precedes,Bool.false_eq_true,↓reduceIte,ofPred_and] <;>
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

lemma prod_measure (S : Set ℝ) :
    vol S = (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (interior S)) := by
  rw [Measure.prod_restrict]; rfl

lemma quad_measure (S : Set ℝ) :
    vol₂ S = (volume : Measure Quad).restrict (box S ×ˢ box S) := by
  unfold vol₂ vol
  rw [Measure.prod_restrict]; rfl

lemma ae_box (S : Set ℝ) : ∀ᵐ x ∂vol S, x ∈ box S := ae_restrict_mem open_box.measurableSet

lemma ae_quad (S : Set ℝ) : ∀ᵐ z ∂vol₂ S, z ∈ box S ×ˢ box S := by
  rw [quad_measure]; exact ae_restrict_mem (open_box.prod open_box).measurableSet

lemma cont_P (hu : Continuous u) (hv : Continuous v) : Continuous (P u v) := by
  exact (hu.comp continuous_fst).mul (hv.comp continuous_snd)

lemma cont_Q (hu : Continuous u) (hv : Continuous v) : Continuous (Q u v) := by
  exact (hu.comp (continuous_fst.fst.prodMk continuous_snd.snd)).mul
    (hv.comp (continuous_snd.fst.prodMk continuous_fst.snd))

lemma int_P (hu : SummableField S u) (hv : SummableField S v) :
    Integrable (P u v) (vol₂ S) := hu.int.mul_prod hv.int

lemma Q_bdd (hu : SummableField S u) (hv : SummableField S v) :
    ∃ C : ℝ, ∀ z, ‖Q u v z‖ ≤ C := by
  obtain ⟨A,hA⟩ := hu.bdd
  obtain ⟨D,hD⟩ := hv.bdd
  refine ⟨A*D,fun z => ?_⟩
  rw [Q,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hA _ trivial) (hD _ trivial) (abs_nonneg _)
    ((abs_nonneg _).trans (hA 0 trivial))

lemma int_B (hu : SummableField S u) (hv : SummableField S v) (r : Bool) :
    Integrable (B u v r) (vol₂ S) := by
  obtain ⟨C,hC⟩ := Q_bdd hu hu
  have h0 := (int_P hv hu).bdd_mul (cont_Q hu.cont hu.cont).aestronglyMeasurable
    (Eventually.of_forall hC)
  cases r
  · obtain ⟨D,hD⟩ := Q_bdd hu hv
    exact ((int_P hu hu).mul_bdd (cont_Q hu.cont hv.cont).aestronglyMeasurable
      (Eventually.of_forall hD)).sub h0
  obtain ⟨D,hD⟩ := Q_bdd hv hu
  exact ((int_P hu hu).mul_bdd (cont_Q hv.cont hu.cont).aestronglyMeasurable
    (Eventually.of_forall hD)).sub h0

lemma Profile.int_test (hu : Profile S u) (hv : SummableField S v) (r i : Bool) :
    Integrable (test u v r i) (vol₂ S) := by
  have hc := hu.u0.cont
  have hm : Measurable (mask u i) :=
    (measurable_weight.comp ((cont_P hc hc).prodMk (cont_Q hc hc)).measurable).indicator
      (open_ordered i).measurableSet
  apply (int_B hu.u0 hv r).bdd_mul hm.aestronglyMeasurable (c := 1)
  filter_upwards [ae_quad S] with z hz
  rw [mask,Real.norm_eq_abs]
  by_cases hi : z ∈ ordered i
  · rw [indicator_of_mem hi,abs_of_nonneg (weight_nonneg _ _)]
    exact weight_le (mul_pos (hu.pos _ hz.1) (hu.pos _ hz.2)).le
      (mul_pos (hu.pos (z.1.1,z.2.2) ⟨hz.1.1,hz.2.2⟩) (hu.pos (z.2.1,z.1.2) ⟨hz.2.1,hz.1.2⟩)).le
  rw [indicator_of_notMem hi,abs_zero]; exact zero_le_one

end Tangential.Sections

