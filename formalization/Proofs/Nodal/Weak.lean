module
public import Proofs.Nodal.Cut

/-! Restriction by a nodal set is legitimate for the full weak jet. -/
@[expose] public noncomputable section
namespace Tangential.Nodal
open Set MeasureTheory Filter
open scoped Topology ContDiff
variable {f g : Field} {F : ℕ → Field} {S : Set Pt} {C T : ℝ}

def part (S : Set Pt) (f : Field) : Jet :=
  (S.indicator f,S.indicator (dx f),S.indicator (dy f))
def repeats (S : Set Pt) (T : ℝ) := ∀ x, move T x ∈ S ↔ x ∈ S

lemma test_limit (hf : Continuous f) (hF : ∀ n, Continuous (F n))
    (hg : Continuous g) (hs : HasCompactSupport g)
    (hb : ∀ n x, |F n x| ≤ C*|f x|)
    (hl : ∀ x, ∀ᶠ n in atTop, F n x = S.indicator f x) :
    Tendsto (fun n => ∫ x, F n x*g x) atTop (𝓝 (∫ x, S.indicator f x*g x)) := by
  have hi := (int_product_test hf hg hs).abs.const_mul C
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hF n).mul hg).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb n x) (abs_nonneg _)
  exact Eventually.of_forall fun x => (tendsto_const_nhds.congr' (EventuallyEq.symm (hl x))).mul_const _

namespace Side
variable (h : Side S f)
include h

lemma weak_dir (e : Pt) : Partial e (S.indicator f) (S.indicator (dir e f)) := by
  have hi := ((dir_cont h.smooth e).locallyIntegrable (μ := volume)).indicator h.opened.measurableSet
  apply (partial_iff (h.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hi.locallyIntegrableOn _)).mpr
  intro φ hφ
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have h2 : HasCompactSupport (dir e φ) :=
    (hφ.2.1.fderiv ℝ).comp_left (g := fun L : Pt →L[ℝ] ℝ => L e) rfl
  obtain ⟨C,hC⟩ := h.estimates e
  have hL := test_limit (dir_cont h.smooth e) (fun n => dir_cont (h.smooth_cut n) e)
    hφ.1.continuous hφ.2.1 (fun n x => (hC n x).2) (fun x => (h.limits e x).2)
  have hR := test_limit h.smooth.continuous (fun n => (h.smooth_cut n).continuous)
    (dir_cont h1 e) h2 (fun n x => (hC n x).1) (fun x => (h.limits e x).1)
  exact tendsto_nhds_unique hL (hR.neg.congr' (Eventually.of_forall fun n =>
    (classical_ibp (h.smooth_cut n) hφ.1 hφ.2.1 e).symm))

lemma weak : WeakJet univ (part S f) := by
  have hd := h.smooth.differentiable one_ne_zero
  have hx : dx f = dir (1,0) f := funext fun x => dx_eq (hd x)
  have hy : dy f = dir (0,1) f := funext fun x => dy_eq (hd x)
  rw [part,hx,hy]
  exact weak_jet_iff.mpr ⟨h.weak_dir _,h.weak_dir _⟩

omit h in
lemma periodic (hs : repeats S T) (hg : Period g T) : Period (S.indicator g) T := by
  funext x
  change S.indicator g (move T x) = _
  by_cases hx : x ∈ S
  · rw [indicator_of_mem ((hs x).mpr hx),indicator_of_mem hx]
    exact congrFun hg x
  rw [indicator_of_notMem (mt (hs x).mp hx),indicator_of_notMem hx]

lemma form (hs : repeats S T) (hf : CellForm (some T) (jet f)) :
    CellForm (some T) (part S f) := by
  obtain ⟨ht,hf',hx,hy⟩ := hf.2.2
  have hm := h.opened.measurableSet.nullMeasurableSet (μ := volume.restrict (region (some T)))
  refine ⟨h.weak,confined_iff.mpr ⟨⟨hf.l2.indicator hm,hf.2.1.1.2.1.indicator hm,
    hf.2.1.1.2.2.indicator hm⟩,?_⟩,ht,periodic hs hf',periodic hs hx,periodic hs hy⟩
  have he : normalWeight * (part S f).1 = S.indicator (normalWeight*f) := by
    ext x
    by_cases hx : x ∈ S <;> simp [part,hx]
  rw [he]
  exact (confined_iff.mp hf.2.1).2.indicator hm

end Side
end Tangential.Nodal

