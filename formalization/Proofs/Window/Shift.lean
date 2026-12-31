module
public import Proofs.Window.Pair

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

open scoped Convolution
variable (φ : Test D) {u v : M} {e : Pt}

def avg (u : M) (z : Pt) := (Window.ofTest φ).op u z
lemma avg_cont (u : M) : Continuous (avg φ u) := ((Window.ofTest φ).op u).continuous

lemma avg_eq (u : M) (z : Pt) : avg φ u z = ∫ p in D, u p * φ.val (p-z) :=
  Window.formula .. 

lemma avg_deriv (u : M) {γ : ℝ → Pt} {t : ℝ} (h : HasDerivAt γ e t) :
    HasDerivAt (fun s => avg φ u (γ s))
      (-(∫ p in D, u p * fderiv ℝ φ.val (p-γ t) e)) t := by
  let g : Field := φ.val ∘ fun p => -p
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hc : HasCompactSupport g := φ.property.2.1.comp_homeomorph (Homeomorph.neg Pt)
  have hd : ContDiff ℝ 1 g :=
    (φ.property.1.comp contDiff_id.neg).of_le (by simp)
  have hi : LocallyIntegrable (D.indicator ⇑u) :=
    ((memLp_indicator_iff_restrict opened.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)).locallyIntegrable (by norm_num)
  have he : avg φ u = D.indicator ⇑u ⋆[L,volume] g := by
    funext z
    rw [avg_eq,convolution_mul,← integral_indicator opened.measurableSet]
    simp only [g,Function.comp_apply,neg_sub,indicator_mul_left]
  rw [he]
  have hh := (hc.hasFDerivAt_convolution_right L hi hd (γ t)).comp_hasDerivAt t h
  rw [convolution_precompR_apply L hi (hc.fderiv _) (hd.continuous_fderiv one_ne_zero),
    convolution_mul] at hh
  have hf (p : Pt) : fderiv ℝ g p e = -fderiv ℝ φ.val (-p) e := by
    change fderiv ℝ (φ.val ∘ (-id : Pt → Pt)) p e = _
    rw [fderiv_comp p (φ.property.1.differentiable (by simp) _)
      (differentiableAt_id.neg)]
    simp [fderiv_neg]
  simp only [hf,neg_sub,mul_neg,integral_neg] at hh
  rw [← integral_indicator opened.measurableSet]
  simp only [indicator_mul_left]
  exact hh

lemma avg_weak (hw : W opened e u v) {γ : ℝ → Pt} {t : ℝ} (h : HasDerivAt γ e t)
    (ht : 0 ≤ (γ t).2) :
    HasDerivAt (fun s => avg φ u (γ s)) (avg φ v (γ t)) t := by
  have hs : testOn D (φ.val ∘ (fun p => p-γ t)) := by
    have hc : ContDiff ℝ ∞ (fun p => p-γ t) := contDiff_id.sub contDiff_const
    refine ⟨φ.property.1.comp hc,φ.property.2.1.comp_homeomorph (Homeomorph.subRight _),
      (tsupport_comp_subset_preimage _ hc.continuous).trans ?_⟩
    intro p hp
    have hn : 0 < p.2 - (γ t).2 := φ.property.2.2 hp
    exact lt_of_le_of_lt ht (sub_pos.mp hn)
  have hi := (w_iff opened hw.locallyIntegrableOn hw.locallyIntegrableOn_deriv).mp hw _ hs
  have he (p : Pt) : fderiv ℝ (φ.val ∘ (fun q => q-γ t)) p =
      fderiv ℝ φ.val (p-γ t) := by
    rw [fderiv_comp (f:=fun q : Pt => q-γ t) p (φ.property.1.differentiable (by simp) _)
      (differentiableAt_id.sub_const (γ t))]
    rw [fderiv_sub_const (f:=fun q : Pt => q)]; simp
  simp only [he,Function.comp_apply] at hi
  rw [avg_eq,hi]
  exact avg_deriv φ u h

end Tangential.Wall.Flat
