module
public import Proofs.ModeIntegral.Wave

/-! Strip decay and projected background bounds in cell units. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

variable (P : Wall.Layer.Patch g) {N : Solutions}

variable (hH : Tendsto H atTop (𝓝[>] 0)) (hρ : 0 < ρ)
    (v₀ : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n))
    (hf : First (waves P ρ H Y Z U) f)

include v₀ in
lemma smooth_waves (ρ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (waves P ρ H Y Z U n) :=
  smooth_dilate ((v₀ n).window_smooth P) _

include hH hρ v₀ hf

lemma strip : StripDecay f (b.a/2*ρ⁻¹) := by
  intro A
  obtain ⟨M,hM,he⟩ := guard P hH hρ v₀ A
  refine ⟨M,hM,fun p hp => ?_⟩
  have ht := (he.and (enters hH (ρ⁻¹*p.1))).mono fun n hn => hn.1 p hn.2 hp
  exact ⟨le_of_tendsto (hf.value.point p).abs (ht.mono fun _ h => h.1),
    le_of_tendsto (hf.normal.point p).abs (ht.mono fun _ h => h.2.1),
    le_of_tendsto (hf.tangent.point p).abs (ht.mono fun _ h => h.2.2)⟩

lemma ambient : Ambient ρ H (waves P ρ H Y Z U) f := by
  have hs := smooth_waves P v₀ ρ
  have ha := b.apos
  have hd : Continuous (dy f) := (contDiff_dy hf.regular (m:=0) (by simp)).continuous
  have ht (M : ℝ) (hM : 0 < M) (p : Pt) :
      M*exp (-(b.a/2*ρ⁻¹)*|p.1|) ≤ M :=
    mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _)))
  refine ⟨⟨hs,?_,hf.value,hf.regular.continuous⟩,
    ⟨fun n => dy_smooth (hs n),?_,hf.tangent,hd⟩,hf.regular⟩
  · intro A
    obtain ⟨M,hM,he⟩ := guard P hH hρ v₀ A
    exact ⟨M,hM,he.mono fun n hn p hp hy => (hn p hp hy).1.trans (ht M hM p)⟩
  intro A
  obtain ⟨M,hM,he⟩ := guard P hH hρ v₀ A
  exact ⟨M,hM,he.mono fun n hn p hp hy => (hn p hp hy).2.2.trans (ht M hM p)⟩

end Tangential.ModeIntegral
