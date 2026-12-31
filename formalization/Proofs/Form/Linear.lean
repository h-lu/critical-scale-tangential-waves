module
public import Proofs.Counts.Positive

/-! The additive and scalar structure of the exact weak form domain. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {f g : Field} {t : Option ℝ} {S : Set Pt} {v w : Jet}

lemma Allowed.zero (h : Allowed t f) : Allowed t 0 := by
  cases t with
  | none => trivial
  | some T => exact ⟨h.1,rfl⟩
lemma Allowed.smul (h : Allowed t f) (a : ℝ) : Allowed t (a • f) := by
  cases t with
  | none => trivial
  | some T => exact ⟨h.1,congrArg (a • ·) h.2⟩

lemma WeakJet.add (h : WeakJet univ v) (h' : WeakJet univ w) : WeakJet univ (v+w) := by
  obtain ⟨h1,h2⟩ := weak_jet_iff.mp h
  obtain ⟨h3,h4⟩ := weak_jet_iff.mp h'
  exact weak_jet_iff.mpr ⟨h1.add h3,h2.add h4⟩

lemma WeakJet.smul (h : WeakJet univ v) (a : ℝ) : WeakJet univ (a • v) := by
  obtain ⟨h1,h2⟩ := weak_jet_iff.mp h
  exact weak_jet_iff.mpr ⟨h1.const_smul a,h2.const_smul a⟩

def normalWeight : Field := fun x => Real.sqrt |x.1|

lemma confined_iff : Confined S v ↔ SquareJet S v ∧
    MemLp (normalWeight*v.1) 2 (volume.restrict S) := by
  unfold Confined
  refine and_congr_right fun h => ?_
  have hm := (show Continuous normalWeight by unfold normalWeight; fun_prop).aestronglyMeasurable
    (μ := volume.restrict S)
  rw [memLp_two_iff_integrable_sq (hm.mul h.1.aestronglyMeasurable)]
  simp only [Pi.mul_apply,normalWeight,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  rfl

lemma Confined.add (h : Confined S v) (k : Confined S w) : Confined S (v+w) := by
  refine confined_iff.mpr ⟨⟨h.1.1.add k.1.1,h.1.2.1.add k.1.2.1,h.1.2.2.add k.1.2.2⟩,?_⟩
  rw [Prod.fst_add,mul_add]
  exact (confined_iff.mp h).2.add (confined_iff.mp k).2

lemma Confined.smul (h : Confined S v) (a : ℝ) : Confined S (a • v) := by
  refine confined_iff.mpr ⟨⟨h.1.1.const_smul a,h.1.2.1.const_smul a,h.1.2.2.const_smul a⟩,?_⟩
  change MemLp (normalWeight * (a • v.1)) 2 _
  rw [mul_smul_comm]
  exact (confined_iff.mp h).2.const_smul a

lemma cellForm_iff : CellForm t v ↔ WeakJet univ v ∧ Confined (region t) v ∧
    Allowed t v.1 ∧ Allowed t v.2.1 ∧ Allowed t v.2.2 := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.pair.1.val,h.pair.1.der,h.pair.2.der⟩,?_⟩
  rintro ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,?_⟩
  cases t with
  | none => trivial
  | some T => exact ⟨h3.1,h3.2,h4.2,h5.2⟩

namespace CellForm

lemma add (h : CellForm t v) (k : CellForm t w) : CellForm t (v+w) :=
  cellForm_iff.mpr ⟨h.1.add k.1,h.2.1.add k.2.1,h.pair.1.val.add k.pair.1.val,
    h.pair.1.der.add k.pair.1.der,h.pair.2.der.add k.pair.2.der⟩

lemma smul (h : CellForm t v) (a : ℝ) : CellForm t (a • v) :=
  cellForm_iff.mpr ⟨h.1.smul a,h.2.1.smul a,h.pair.1.val.smul a,
    h.pair.1.der.smul a,h.pair.2.der.smul a⟩

lemma sub (h : CellForm t v) (k : CellForm t w) : CellForm t (v-w) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma zero (ha : Allowed t f) : CellForm t 0 := by
  have hw := jet_weak (show ContDiff ℝ 1 (0 : Field) from contDiff_const)
  have h0 : MemLp (0 : Field) 2 (volume.restrict (region t)) := MemLp.zero
  refine cellForm_iff.mpr ⟨?_,confined_iff.mpr ⟨⟨h0,h0,h0⟩,?_⟩,ha.zero,ha.zero,ha.zero⟩
  · simpa [jet] using! hw
  · simp

lemma sum {ι : Type*} {b : ι → Jet} (ha : Allowed t f) (s : Finset ι)
    (h : ∀ i ∈ s, CellForm t (b i)) : CellForm t (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mass_nonneg (t : Option ℝ) (v : Jet) : 0 ≤ cellMass t v :=
  integral_nonneg fun _ => sq_nonneg _

end CellForm
end Tangential

