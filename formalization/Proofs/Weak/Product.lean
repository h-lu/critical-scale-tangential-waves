module
public import Proofs.Weak.Belt
public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-! Conversion of the R2 distributional derivative tests and the weak
Leibniz rule, applied locally before integration on the quotient. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter TauCeti
open scoped Topology ContDiff ENNReal

abbrev Partial (e : Pt) (f g : Field) := HasWeakLineDerivOn volume ⊤ f g e
def localL2 (f : Field) := ∀ K : Set Pt, IsCompact K → MemLp f 2 (volume.restrict K)

structure FormPartial (t : Option ℝ) (e : Pt) (f g : Field) : Prop where
  weak : Partial e f g
  val : Allowed t f
  der : Allowed t g
  valL2 : MemLp f 2 (volume.restrict (region t))
  derL2 : MemLp g 2 (volume.restrict (region t))

structure IntPartial (t : Option ℝ) (e : Pt) (f g : Field) : Prop where
  weak : Partial e f g
  val : Allowed t f
  der : Allowed t g
  valL1 : IntegrableOn f (region t)
  derL1 : IntegrableOn g (region t)

variable {e : Pt} {v : Jet} {f f' g g' : Field} {t : Option ℝ}

lemma Allowed.add (hf : Allowed t f) (hg : Allowed t g) : Allowed t (f+g) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,congrArg₂ (·+·) hf.2 hg.2⟩
lemma Allowed.sub (hf : Allowed t f) (hg : Allowed t g) : Allowed t (f-g) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,congrArg₂ (·-·) hf.2 hg.2⟩

lemma partial_iff (hf : LocallyIntegrableOn f univ) (hg : LocallyIntegrableOn g univ) :
    Partial e f g ↔ ∀ φ, testOn univ φ →
      (∫ x, g x*φ x) = -(∫ x, f x * fderiv ℝ φ x e) := by
  rw [Partial,hasWeakLineDerivOn_iff hf hg]
  constructor
  · intro h φ hφ
    have hh := h φ hφ.1 hφ.2.1 hφ.2.2
    simp only [smul_eq_mul,(hφ.1.differentiable (by simp) _).lineDeriv_eq_fderiv] at hh
    simpa only [mul_comm] using (neg_eq_iff_eq_neg.mp hh.symm)
  · intro h φ hr hc hs
    have hh := h φ ⟨hr,hc,hs⟩
    simp only [smul_eq_mul,(hr.differentiable (by simp) _).lineDeriv_eq_fderiv]
    simpa only [mul_comm] using (neg_eq_iff_eq_neg.mp hh.symm)

lemma weak_jet_iff :
    WeakJet univ v ↔ Partial (1,0) v.1 v.2.1 ∧ Partial (0,1) v.1 v.2.2 := by
  constructor
  · intro hv
    refine ⟨(partial_iff hv.1 hv.2.1).mpr (fun φ hφ => ?_),
      (partial_iff hv.1 hv.2.2.1).mpr (fun φ hφ => ?_)⟩
    · simpa only [Measure.restrict_univ,dx_eq (hφ.1.differentiable (by simp) _)] using
        (hv.2.2.2 φ hφ).1
    · simpa only [Measure.restrict_univ,dy_eq (hφ.1.differentiable (by simp) _)] using
        (hv.2.2.2 φ hφ).2
  · rintro ⟨h,k⟩
    refine ⟨h.locallyIntegrableOn,h.locallyIntegrableOn_deriv,k.locallyIntegrableOn_deriv,
      fun φ hφ => ?_⟩
    simp only [Measure.restrict_univ,dx_eq (hφ.1.differentiable (by simp) _),
      dy_eq (hφ.1.differentiable (by simp) _)]
    exact ⟨(partial_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h φ hφ,
      (partial_iff k.locallyIntegrableOn k.locallyIntegrableOn_deriv).mp k φ hφ⟩

lemma CellForm.pair (hv : CellForm t v) :
    FormPartial t (1,0) v.1 v.2.1 ∧ FormPartial t (0,1) v.1 v.2.2 := by
  obtain ⟨hx,hy⟩ := weak_jet_iff.mp hv.1
  have hi := hv.2.1.1
  have ha : Allowed t v.1 ∧ Allowed t v.2.1 ∧ Allowed t v.2.2 := by
    cases t with
    | none => exact ⟨trivial,trivial,trivial⟩
    | some T =>
      have hh : 0 < T ∧ PeriodJet T v := hv.2.2
      exact ⟨⟨hh.1,hh.2.1⟩,⟨hh.1,hh.2.2.1⟩,⟨hh.1,hh.2.2.2⟩⟩
  exact ⟨⟨hx,ha.1,ha.2.1,hi.1,hi.2.1⟩,⟨hy,ha.1,ha.2.2,hi.1,hi.2.2⟩⟩

lemma partial_mul (hf : Partial e f f') (hg : Partial e g g')
    (h1 : localL2 f) (h2 : localL2 f') (h3 : localL2 g) (h4 : localL2 g') :
    Partial e (f*g) (f'*g+f*g') :=
  hf.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le hg
    (fun K h _ => h1 K h) (fun K h _ => h2 K h) (fun K h _ => h3 K h) (fun K h _ => h4 K h)

namespace FormPartial
variable (hf : FormPartial t e f f')
include hf
lemma loc_val : localL2 f := hf.val.local_l2 hf.valL2 hf.weak.locallyIntegrableOn
lemma loc_der : localL2 f' := hf.der.local_l2 hf.derL2 hf.weak.locallyIntegrableOn_deriv

lemma mul (hg : FormPartial t e g g') :
    IntPartial t e (f*g) (f'*g+f*g') :=
  ⟨partial_mul hf.weak hg.weak hf.loc_val hf.loc_der hg.loc_val hg.loc_der,
    hf.val.mul hg.val,(hf.der.mul hg.val).add (hf.val.mul hg.der),
    hf.valL2.integrable_mul hg.valL2,
    (hf.derL2.integrable_mul hg.valL2).add (hf.valL2.integrable_mul hg.derL2)⟩

lemma sub (hg : FormPartial t e g g') : FormPartial t e (f-g) (f'-g') :=
  ⟨hf.weak.sub hg.weak,hf.val.sub hg.val,hf.der.sub hg.der,
    hf.valL2.sub hg.valL2,hf.derL2.sub hg.derL2⟩

end FormPartial
end Tangential

