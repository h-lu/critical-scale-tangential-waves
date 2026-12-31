module
public import Proofs.NeumannGap.Index
public import Proofs.Spectrum.Cut

/-! Weak restrictions to an open nodal interval, including a Neumann endpoint. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace Classical

def trim (f : Line) (S : Set ℝ) : LineJet := (S.indicator f,S.indicator (deriv f))
def cost (U f : Line) : Line := fun x => deriv f x ^ 2 + U x * f x ^ 2
def Boundary (f : Line) (x : ℝ) := f x = 0 ∨ x = 0

variable {f U : Line} {S : Set ℝ} {a b : ℝ}

lemma restrict_int (hm : MeasurableSet S) (hs : S ⊆ ray)
    (p q : Line) (he : ∀ x, q x = if x ∈ S then p x else 0) :
    (∫ s in ray, q s) = ∫ s in S, p s := by
  have hh : q = S.indicator p := funext he
  rw [hh,integral_indicator hm,Measure.restrict_restrict hm,inter_eq_self_of_subset_left hs]

lemma trim_domain (h : Regular f) (hm : MeasurableSet S) (hs : S ⊆ ray)
    (hb : ∀ φ : Test, tsupport φ.1 ⊆ ray →
      (∫ x in S, deriv f x * φ.1 x) = -(∫ x in S, f x * deriv φ.1 x)) :
    LineDomain ray (trim f S) := by
  refine ⟨(h.size.mass.indicator hm.nullMeasurableSet).restrict _,
    (h.size.der.indicator hm.nullMeasurableSet).restrict _,?_,fun φ hφ hc ht => ?_⟩
  · apply ((h.size.moment.indicator hm).integrableOn).congr_fun _ measurableSet_Ioi
    intro x _
    by_cases hx : x ∈ S <;> simp [trim,hx]
  have hh := hb ⟨φ,hφ,hc⟩ ht
  change (∫ x in S, deriv f x * φ x) = -(∫ x in S, f x * deriv φ x) at hh
  rw [restrict_int hm hs (fun x => deriv f x * φ x) _ (by
      intro x; by_cases hx : x ∈ S <;> simp [trim,hx]),
    restrict_int hm hs (fun x => f x * deriv φ x) _ (by
      intro x; by_cases hx : x ∈ S <;> simp [trim,hx])]
  exact hh

lemma trim_piece (h : Regular f) (ho : IsOpen S) (hs : S ⊆ ray)
    (hn : S.Nonempty) (hz : ∀ x ∈ S, f x ≠ 0)
    (hd : LineDomain ray (trim f S)) (hi : Integrable (cost U f))
    (he : (∫ x in S, cost U f x) ≤ 0) : Piece U (trim f S) := by
  have hm := ho.measurableSet
  refine ⟨hd,?_,?_,?_⟩
  · rw [lineMass,restrict_int hm hs (fun x => f x^2) _ (by
      intro x; by_cases hx : x ∈ S <;> simp [trim,hx])]
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      h.size.sq.integrableOn).mpr
    exact (ho.measure_pos volume hn).trans_le (measure_mono
      (fun x hx => ⟨pow_ne_zero _ (hz x hx),hx⟩))
  · rw [lineQ,restrict_int hm hs (cost U f) _ (by
      intro x; by_cases hx : x ∈ S <;> simp [trim,cost,hx])]
    exact he
  apply (hi.indicator hm).integrableOn.congr_fun _ measurableSet_Ioi
  intro x _
  by_cases hx : x ∈ S <;> simp [trim,cost,density,hx]

end Tangential.NeumannGap

