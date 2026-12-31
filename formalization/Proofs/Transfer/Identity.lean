module
public import Proofs.Transfer.Fold

/-! Preservation of the quadratic form and localized mass on folding. -/
public noncomputable section
namespace Tangential.Wrap
open Set MeasureTheory Filter Galerkin
variable {T R : ℝ} {f g U : Field} {v : Jet} (ht : 0 < T)

lemma ae_belt (f : Field) :
    extend ht f =ᵐ[volume.restrict (belt (-(T/2)) (-(T/2)+T))] f :=
  (ae_restrict_iff' (belt_meas ..)).mpr (Eventually.of_forall (on_belt ht f))

lemma int_extend (hf : IntegrableOn f (region none)) :
    IntegrableOn (extend ht f) (slab T) ∧
    (∫ x in slab T, extend ht f x) = ∫ x in belt (-(T/2)) (-(T/2)+T), f x := by
  have hi : IntegrableOn f (belt (-(T/2)) (-(T/2)+T)) := hf.mono_set (subset_univ _)
  obtain ⟨hh,he⟩ := (periodic ht f).to_slab ht (hi.congr (ae_belt ht f).symm)
  exact ⟨hh,he.trans (integral_congr_ae (ae_belt ht f))⟩

lemma integral (hR : 2*R < T) (hs : supported R f) (hf : IntegrableOn f (region none)) :
    (∫ x in region (some T), extend ht f x) = ∫ x in region none, f x := by
  rw [region,region,Measure.restrict_univ,(int_extend ht hf).2]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply hs
  by_contra! hn
  exact hx ⟨by linarith [(abs_le.mp hn).1],by linarith [(abs_le.mp hn).2]⟩

lemma l2 (hf : L2Cell none f) (hm : AEStronglyMeasurable (extend ht f) volume) :
    L2Cell (some T) (extend ht f) :=
  (memLp_two_iff_integrable_sq hm.restrict).mpr (int_extend ht hf.integrable_sq).1

lemma form (hR : 2*R < T) (h0 : 0 ≤ R) (hv : compact R v) (h : CellForm none v) :
    CellForm (some T) (fold ht v) := by
  have hw := weak ht hR h0 hv h
  have hm := (locallyIntegrableOn_univ.mp hw.1).aestronglyMeasurable
  have hn := (locallyIntegrableOn_univ.mp hw.2.1).aestronglyMeasurable
  have hp := (locallyIntegrableOn_univ.mp hw.2.2.1).aestronglyMeasurable
  have ht' : Continuous normalWeight := by unfold normalWeight; fun_prop
  exact ⟨hw,confined_iff.mpr ⟨⟨l2 ht h.l2 hm,l2 ht h.2.1.1.2.1 hn,l2 ht h.2.1.1.2.2 hp⟩,
    l2 ht (confined_iff.mp h.2.1).2 (ht'.aestronglyMeasurable.mul hm)⟩,
    ht,periodic ht _,periodic ht _,periodic ht _⟩

lemma congr_period (hg : Period g T) (x : Pt) : extend ht g x = g x := by
  have hi := congrFun (hg.smul_int (toIocDiv ht (-(T/2)) x.2))
    (x.1,toIocMod ht (-(T/2)) x.2)
  simpa only [extend,shift,toIocMod_add_toIocDiv_zsmul] using hi.symm

lemma q (hR : 2*R < T) (hv : compact R v) (h : CellForm none v) (hu : Matched U)
    (hp : Period U T) : cellQ (some T) U (fold ht v) = cellQ none U v := by
  have he : density U (fold ht v) = extend ht (density U v) := by
    funext x
    change _ + 2 * U x * _ = _ + 2 * extend ht U x * _
    rw [congr_period ht hp]; rfl
  rw [q_eq,q_eq,he]
  refine integral ht hR ?_ (h.int_density hu)
  intro x hx
  simp [density,hv.1 x hx,hv.2.1 x hx,hv.2.2 x hx]

lemma prod (hR : 2*R < T) (hs : supported R f)
    (hg : Period g T) (hi : IntegrableOn (f*g) (region none)) :
    pair (some T) (extend ht f) g = pair none f g := by
  have he : extend ht (f*g) = extend ht f*g := by
    change extend ht f * extend ht g = _
    rw [show extend ht g = g from funext (congr_period ht hg)]
  have hh := integral ht hR (f := f*g) (fun x hx => by simp [hs x hx]) hi
  rw [he] at hh
  exact hh

end Tangential.Wrap

