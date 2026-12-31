module
public import Proofs.DeformGap.Pair

/-! Complexification of the two moment tests and the strict variational bound in both scalar fields. -/
@[expose] public noncomputable section
namespace Tangential.DeformGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap WholeGap Deformation

variable {Z U : Field} {T a η β : ℝ}

def realQ (U : Field) (η : ℝ) (w : Double) :=
  mean η (cellQ none U w.1) (cellQ none U w.2)
def complexQ (T : ℝ) (U : Field) (η : ℝ) (w : CDouble) :=
  mean η (twistQ T U w.1) (twistQ T U w.2)

def realPart (w : CDouble) : Double := (reJet w.1,reJet w.2)
def imagPart (w : CDouble) : Double := (imJet w.1,imJet w.2)

def extend (L : Double →ₗ[ℝ] (Fin 2 → ℝ)) : CDouble →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w i := ⟨L (realPart w) i,L (imagPart w) i⟩
  map_add' v w := by
    have hr : realPart (v+w) = realPart v + realPart w := Prod.ext (reJet_add ..) (reJet_add ..)
    have hi : imagPart (v+w) = imagPart v + imagPart w := Prod.ext (imJet_add ..) (imJet_add ..)
    funext i
    apply Complex.ext <;> simp [hr,hi]
  map_smul' z v := by
    have hr : realPart (z • v) = z.re • realPart v + (-z.im) • imagPart v :=
      Prod.ext (reJet_smul ..) (reJet_smul ..)
    have hi : imagPart (z • v) = z.im • realPart v + z.re • imagPart v :=
      Prod.ext (imJet_smul ..) (imJet_smul ..)
    funext i
    apply Complex.ext <;> simp [hr,hi,Complex.mul_re,Complex.mul_im,sub_eq_add_neg,add_comm]

lemma on_strip {v : Jet} (h : WeakJet univ v ∧ Confined (slab T) v) :
    StripTest (slab T) v := by
  have hw := (Wall.weak_iff isOpen_univ).mp h.1
  exact ⟨(Wall.weak_iff (slab_o T)).mpr ⟨hw.1.mono (subset_univ _),hw.2.mono (subset_univ _)⟩,h.2⟩

lemma rank_complex (h : RealDoubleRank (slab T) Z U η a) (β : ℝ) :
    ∃ L : CDouble →ₗ[ℂ] (Fin 2 → ℂ), ∀ v, twistD T β Z v → L v = 0 →
      a * cMass T v ≤ complexQ T U η v := by
  obtain ⟨L,hL⟩ := h
  refine ⟨extend L,fun v hv he => ?_⟩
  have hr : L (realPart v) = 0 :=
    funext fun i => congrArg Complex.re (congrFun he i)
  have hi : L (imagPart v) = 0 :=
    funext fun i => congrArg Complex.im (congrFun he i)
  have h1 := hL _ _ (on_strip hv.1.real) (on_strip hv.2.1.real) hv.2.2.1 hr
  have h2 := hL _ _ (on_strip hv.1.imag) (on_strip hv.2.1.imag) hv.2.2.2 hi
  unfold cMass twistMass complexQ twistQ cellQ
  change _ ≤ mean η (Q (slab T) U (reJet v.1) + Q (slab T) U (imJet v.1))
    (Q (slab T) U (reJet v.2) + Q (slab T) U (imJet v.2))
  unfold mean at *
  linarith only [h1,h2]

theorem real_gap (h : RealDoubleRank univ Z U η a) :
    ¬ Directions ℝ (Below (planeD Z) planeMass (realQ U η) a) 3 := by
  rintro ⟨v,hv⟩
  obtain ⟨L,hL⟩ := h
  obtain ⟨b,hb,he⟩ := excess_coordinates 3 (by decide : Fintype.card (Fin 2) < 3)
    (fun i => L (v i))
  have hk := hv b hb
  have hd := hk.1
  have hz : L (∑ i, b i • v i) = 0 := by
    ext j
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using he j
  exact hk.2.2.not_ge (hL _ _ ⟨hd.1.1,hd.1.2.1⟩ ⟨hd.2.1.1,hd.2.1.2.1⟩ hd.2.2 hz)

theorem complex_gap (h : RealDoubleRank (slab T) Z U η a) (β : ℝ) :
    ¬ Directions ℂ (Below (twistD T β Z) (cMass T) (complexQ T U η) a) 3 := by
  rintro ⟨v,hv⟩
  obtain ⟨L,hL⟩ := rank_complex h β
  obtain ⟨b,hb,he⟩ := Floquet.excess (by decide : Fintype.card (Fin 2) < 3)
    (fun i => L (v i))
  have hk := hv b hb
  apply hk.2.2.not_ge
  refine hL _ hk.1 ?_
  ext j
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using he j

end Tangential.DeformGap

