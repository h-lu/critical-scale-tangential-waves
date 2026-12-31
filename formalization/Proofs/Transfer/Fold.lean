module
public import Proofs.Transfer.Belt
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Periodize a tangentially compact plane test. The new seam lies in a
zero neighborhood. This works for distributional derivatives throughout. -/
@[expose] public noncomputable section
namespace Tangential.Wrap
open Set MeasureTheory Filter TauCeti
open scoped Topology
variable {T R : ℝ} {f g : Field} {v : Jet} {e : Pt}

def supported (R : ℝ) (f : Field) := ∀ x : Pt, R < |x.2| → f x = 0
def compact (R : ℝ) (v : Jet) := supported R v.1 ∧ supported R v.2.1 ∧ supported R v.2.2

def extend (ht : 0 < T) (f : Field) : Field :=
  fun x => f (x.1,toIocMod ht (-(T/2)) x.2)

def fold (ht : 0 < T) (v : Jet) : Jet := (extend ht v.1, extend ht v.2.1, extend ht v.2.2)

variable (ht : 0 < T)

lemma periodic (f : Field) : Period (extend ht f) T := by
  funext x
  simp only [shift,extend,toIocMod_periodic ht (-(T/2)) x.2]

lemma on_belt (f : Field) (x : Pt) (hx : x ∈ belt (-(T/2)) (-(T/2)+T)) :
    extend ht f x = f x := by
  have he : toIocMod ht (-(T/2)) x.2 = x.2 := (toIocMod_eq_iff ht).mpr ⟨hx,0,by simp⟩
  simp [extend,he]

lemma on_open (h : supported R f) (x : Pt) (hx : |x.2| < T-R)
    (h0 : 0 ≤ R) : extend ht f x = f x := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  rcases lt_or_ge (-(T/2)) x.2 with hl|hl
  · rcases le_or_gt x.2 (-(T/2)+T) with hr|hr
    · exact on_belt ht f x ⟨hl,hr⟩
    have he : toIocMod ht (-(T/2)) x.2 = x.2-T :=
      (toIocMod_eq_iff ht).mpr ⟨⟨by linarith,by linarith⟩,1,by simp⟩
    rw [extend,he,h x (lt_of_lt_of_le (by linarith) (le_abs_self _))]
    exact h _ (lt_of_lt_of_le (by dsimp; linarith) (neg_le_abs _))
  have he : toIocMod ht (-(T/2)) x.2 = x.2+T :=
    (toIocMod_eq_iff ht).mpr ⟨⟨by linarith,by linarith⟩,-1,by simp⟩
  rw [extend,he,h x (lt_of_lt_of_le (by linarith) (neg_le_abs _))]
  exact h _ (lt_of_lt_of_le (by dsimp; linarith) (le_abs_self _))

lemma near (h : supported R f) (h0 : 0 ≤ R) (n : ℤ)
    (x : Pt) (hx : |x.2+n • T| < T-R) : shift f (n • T) x = extend ht f x :=
  (on_open ht h (x.1,x.2+n • T) hx h0).symm.trans (congrFun ((periodic ht f).smul_int n) x)

lemma partial_extend (hR : 2*R < T) (h0 : 0 ≤ R) (hf : supported R f) (hg : supported R g)
    (h : ∀ a, Partial e (shift f a) (shift g a)) : Partial e (extend ht f) (extend ht g) := by
  apply hasWeakLineDerivOn_iff_locally.mpr
  intro x _
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico ht x.2 (-(T/2))
  let S : TopologicalSpace.Opens Pt := ⟨{y : Pt | |y.2+(-k) • T| < T-R},
    isOpen_lt ((continuous_snd.add continuous_const).abs) continuous_const⟩
  have hx : x ∈ S := by
    change |x.2+(-k) • T| < T-R
    rw [neg_smul,abs_lt]
    constructor <;> linarith [hk.1,hk.2]
  have hh := (h ((-k) • T)).mono (show S ≤ ⊤ from le_top)
  refine ⟨S,hx,(hh.congr_ae ?_).congr_ae_deriv ?_⟩
  · exact (ae_restrict_iff' S.isOpen.measurableSet).mpr
      (Eventually.of_forall (near ht hf h0 (-k)))
  · exact (ae_restrict_iff' S.isOpen.measurableSet).mpr
      (Eventually.of_forall (near ht hg h0 (-k)))

lemma weak (hR : 2*R < T) (h0 : 0 ≤ R) (hv : compact R v) (h : CellForm none v) :
    WeakJet univ (fold ht v) := weak_jet_iff.mpr
  ⟨partial_extend ht hR h0 hv.1 hv.2.1 (fun a => (h.translate a).pair.1.weak),
    partial_extend ht hR h0 hv.1 hv.2.2 (fun a => (h.translate a).pair.2.weak)⟩

end Tangential.Wrap

