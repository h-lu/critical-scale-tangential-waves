module
public import Proofs.MovingTest.Classical

/-! Bootstrap all scalar moments together and obtain a smooth finite-rank source. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f R V : Field} {η : ℝ} {u : Jet}

namespace Reduced

lemma smooth_n (h : Reduced V R η u) (n : ℕ) (hf : Good f) :
    ContDiff ℝ n (coordM u f) ∧ ContDiff ℝ n (coordD u f) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact ⟨(h.M hf).2,(h.D hf).2⟩
  | succ n ih =>
    have he : ContDiff ℝ n (coordE V R u) :=
      (((contDiff_const.mul (ih h.axis).1).mul
        ((h.axis.projected (h.axis.operator h.potential)).of_le (by simp))).sub
        (ih (h.axis.operator h.potential)).1).sub (contDiff_const.mul (ih h.axis.y).2)
    have ha : ContDiff ℝ n (coordA V R η u f) :=
      (((ih (hf.operator h.potential)).1.add ((ih hf.y).2.const_smul (2:ℝ))).sub
        (((((ih h.axis).1.mul (((h.axis.operator h.potential).projected hf).of_le (by simp))).sub
        (((ih h.axis).2.mul ((h.axis.y.projected hf).of_le (by simp))).const_smul (2:ℝ))).sub
        (he.mul ((h.axis.projected hf).of_le (by simp)))).const_smul (1-η)))
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,(h.first hf).2,(h.next hf).2]
    exact ⟨⟨(h.first hf).1,by simp,(ih hf).2⟩,⟨(h.next hf).1,by simp,ha⟩⟩

lemma smooth (h : Reduced V R η u) (hf : Good f) :
    ContDiff ℝ ∞ (coordM u f) ∧ ContDiff ℝ ∞ (coordD u f) :=
  ⟨contDiff_infty.mpr fun n => (h.smooth_n n hf).1,
    contDiff_infty.mpr fun n => (h.smooth_n n hf).2⟩

lemma smooth_E (h : Reduced V R η u) : ContDiff ℝ ∞ (coordE V R u) :=
  (((contDiff_const.mul (h.smooth h.axis).1).mul
    (h.axis.projected (h.axis.operator h.potential))).sub
    (h.smooth (h.axis.operator h.potential)).1).sub (contDiff_const.mul (h.smooth h.axis.y).2)

end Reduced

def source (V R : Field) (η : ℝ) (u : Jet) :=
  driver V R η (coordM u R) (coordD u R) (coordE V R u)

lemma Reduced.smooth_source (h : Reduced V R η u) : ContDiff ℝ ∞ (source V R η u) :=
  (((((h.smooth h.axis).1.comp contDiff_snd).mul (h.axis.operator h.potential).smooth).sub
    ((((h.smooth h.axis).2.comp contDiff_snd).mul h.axis.y.smooth).const_smul (2:ℝ))).sub
    ((h.smooth_E.comp contDiff_snd).mul h.axis.smooth)).const_smul (1-η)

lemma Reduced.source_ae (h : Reduced V R η u) :
    rhs V R η u =ᵐ[volume] source V R η u := by
  have ha := Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
  filter_upwards [ha.ae_eq_comp (h.M h.axis).1,ha.ae_eq_comp (h.D h.axis).1,ha.ae_eq_comp h.E.1]
    with x h1 h2 h3
  simp only [Function.comp_apply] at h1 h2 h3
  simp only [rhs,source,driver,transverse,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,h1,h2,h3]

lemma Reduced.distribution (h : Reduced V R η u) (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    pair u.1 (op V f) = pair (source V R η u) f :=
  (h.eq f hd hc).trans ((h.rhs_pair (good_of_rapid (compact_rapid hd hc)) (of_compact hc)).2.symm.trans
    (integral_congr_ae (h.source_ae.mono fun _ he => congrArg (· * _) he)))

end Tangential.MovingTest

