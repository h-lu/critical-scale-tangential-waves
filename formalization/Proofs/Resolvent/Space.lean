module
public import Proofs.Neumann.Regular

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

abbrev Space (S : Set Pt) := C(↥(closure S),ℝ)

variable {S : Set Pt} {u v : Field} {x : Pt}

def restrict (h : ContinuousOn u (closure S)) : Space S :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩

lemma restrict_apply (h : ContinuousOn u (closure S)) (p : closure S) :
    restrict h p = u p := rfl

open Classical in
def extend (f : Space S) : Field := fun p => if hp : p ∈ closure S then f ⟨p,hp⟩ else 0

lemma extend_apply (f : Space S) (hx : x ∈ closure S) : extend f x = f ⟨x,hx⟩ := by
  simp only [extend,dite_eq_left hx]

lemma extend_cont (f : Space S) : ContinuousOn (extend f) (closure S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closure S).domRestrict (extend f) = f := funext fun p => extend_apply f p.2
  exact h.symm ▸ f.continuous

lemma extend_restrict (hu : ContinuousOn u (closure S)) :
    EqOn (extend (restrict hu)) u (closure S) := fun _ hp => extend_apply _ hp

lemma Domain.mass (h : Domain S) (hu : ContinuousOn u (closure S)) : L S u :=
  (memLp_two_iff_integrable_sq ((hu.mono subset_closure).aestronglyMeasurable
    h.opened.measurableSet)).mpr (((hu.pow 2).integrableOn_compact h.compact).mono_set subset_closure)

lemma Domain.finite (h : Domain S) : IsFiniteMeasure (μ S) :=
  isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono subset_closure).trans_lt
    h.compact.measure_lt_top))

namespace Domain

variable (h : Domain S)

def includeMass : Space S →ₗ[ℝ] H S where
  toFun f := (h.mass (extend_cont f)).toLp _
  map_add' f g := Lp.ext <| (h.mass (extend_cont (f+g))).coeFn_toLp.trans <|
    EventuallyEq.trans (by
      filter_upwards [ae_restrict_mem h.opened.measurableSet] with p hp
      simp only [Pi.add_apply,extend_apply _ (subset_closure hp),ContinuousMap.add_apply])
      ((Lp.coeFn_add ..).trans (((h.mass (extend_cont f)).coeFn_toLp).add
        (h.mass (extend_cont g)).coeFn_toLp)).symm
  map_smul' c f := Lp.ext <| (h.mass (extend_cont (c • f))).coeFn_toLp.trans <|
    EventuallyEq.trans (by
      filter_upwards [ae_restrict_mem h.opened.measurableSet] with p hp
      simp only [Pi.smul_apply,extend_apply _ (subset_closure hp),ContinuousMap.smul_apply])
      ((Lp.coeFn_smul c _).trans (((h.mass (extend_cont f)).coeFn_toLp).const_smul c)).symm

lemma ae_include (f : Space S) : ⇑(h.includeMass f) =ᵐ[μ S] extend f :=
  (h.mass (extend_cont f)).coeFn_toLp

lemma ae_restrict (hu : ContinuousOn u (closure S)) : ⇑(h.includeMass (restrict hu)) =ᵐ[μ S] u := by
  apply (h.ae_include _).trans
  filter_upwards [ae_restrict_mem h.opened.measurableSet] with p hp
  exact extend_restrict hu (subset_closure hp)

lemma injective : Function.Injective h.includeMass := by
  intro f g he
  have ha := h.ae_include f
  rw [he] at ha
  have hb := eq_on_closure h.opened (extend_cont f) (extend_cont g)
    (ha.symm.trans (h.ae_include g))
  ext p
  simpa only [extend_apply _ p.2] using hb p.2

end Domain

end Tangential.Wall
