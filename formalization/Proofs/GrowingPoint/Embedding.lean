module
public import Proofs.GrowingPoint.Gradient

/-! A uniform mixed-derivative embedding with all four L² costs explicit. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest
open StripTrace

variable {ν : ℝ} {F : ℝ → Field} {f : Field}

lemma estimate_point (hd : ContDiff ℝ 2 f)
    (h : L2Cell none f) (hx : L2Cell none (dx f)) (hy : L2Cell none (dy f))
    (hm : L2Cell none (dx (dy f))) (p : Pt) :
    |f p|^2 ≤ 4 * massNorm none f ^ 2 + 2 * massNorm none (dx f)^2 +
      2 * massNorm none (dy f)^2 + massNorm none (dx (dy f))^2 := by
  have hk := mixed_bound hd (t:=none) trivial h hx hy hm p
  simp only [cap,length,inv_one,one_mul,mass_sq] at hk
  have he := hd.differentiable (by decide)
  have ha : mass none (dx (f*f)) ≤ 2*massNorm none f*massNorm none (dx f) := by
    rw [dx_mul he he]; exact mass_pair h hx
  have hb : mass none (dy (f*f)) ≤ 2*massNorm none f*massNorm none (dy f) := by
    rw [dy_mul he he]; exact mass_pair h hy
  linarith only [hk,ha,hb,mixed_mass hd h hx hy hm,
    sq_nonneg (massNorm none f - massNorm none (dx f)),
    sq_nonneg (massNorm none f - massNorm none (dy f)),
    sq_nonneg (massNorm none f - massNorm none (dx (dy f))),
    sq_nonneg (massNorm none (dx f) - massNorm none (dy f))]

lemma IntegralBound.norm (h : IntegralBound ν (square F)) (hf : ∀ t, Continuous (F t)) :
    (∀ t, L2Cell none (F t)) ∧ ∃ C > 0, ∀ t, massNorm none (F t)^2 ≤ C*exp (ν*|t|)^2 := by
  obtain ⟨hi,C,hC,hb⟩ := h
  refine ⟨fun t => ?_,C,hC,fun t => ?_⟩
  · rw [L2Cell,region,Measure.restrict_univ]
    exact (memLp_two_iff_integrable_sq (hf t).aestronglyMeasurable).mpr (hi t)
  rw [massNorm_sq,pair_self,region,sqMass,Measure.restrict_univ]
  exact hb t

lemma point (hf : ∀ t, ContDiff ℝ ∞ (F t)) (h : IntegralBound ν (square F))
    (hx : IntegralBound ν (square (fun t => dx (F t))))
    (hy : IntegralBound ν (square (fun t => dy (F t))))
    (hm : IntegralBound ν (square (fun t => dx (dy (F t))))) :
    ∃ C > 0, ∀ t p, |F t p| ≤ C*exp (ν*|t|) := by
  obtain ⟨h0,A,hA,ha⟩ := h.norm (fun t => (hf t).continuous)
  obtain ⟨h1,B,hB,hb⟩ := hx.norm (fun t => (dx_smooth (hf t)).continuous)
  obtain ⟨h2,C,hC,hc⟩ := hy.norm (fun t => (dy_smooth (hf t)).continuous)
  obtain ⟨h3,D,hD,hd⟩ := hm.norm (fun t => (dx_smooth (dy_smooth (hf t))).continuous)
  refine ⟨√(4*A+2*B+2*C+D),by positivity,fun t p => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [estimate_point ((hf t).of_le (by simp)) (h0 t) (h1 t) (h2 t) (h3 t) p,
    ha t,hb t,hc t,hd t]

end Tangential.GrowingPoint

