module
public import Proofs.SectionSample.Zoom

/-! Periodic samples of frozen directions with uniform estimates independent of accuracy and center. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

variable {g : Geometry} {c : Cells}

def sample (hc : c.Planar) (g : Geometry) (A : ℝ → Field) (n : ℕ) (h : ℝ) (u : Field)
    (y : ℝ) := zoom (scale g y) (axis hc n (g.Scaled A h u y))

structure Family (T : ℝ) (F : ℕ → ℝ → Field) : Prop where
  period : ∀ n, Function.Periodic (F n) T
  smooth : ∀ n y, ContDiff ℝ ∞ (F n y)
  pos : ∀ n y p, 0 < F n y p
  estimates : ∃ a > 0, ∀ i j : ℕ, ∃ C > 0, ∀ n y p,
    |mixed (F n y) i j p| ≤ C * exp (-a*|p.1|)

def samples (hc : c.Planar) (g : Geometry) (A : ℝ → Field) (h : Steps) (u : Solutions)
    (n : ℕ) := sample hc g A n (h n) (u n)

theorem family (hc : c.Planar) (hg : g.Admissible) (A : ℝ → Field) (h : Steps) (u : Solutions) :
    Family g.ell (samples hc g A h u) := by
  have hh (n y) := ((best hc n (g.Scaled A (h n) (u n) y)).chosen.regular hc.1)
  refine ⟨fun n y => ?_,fun n y => zoom_smooth (hh n y).1 _,fun n y p =>
    mul_pos (Real.sqrt_pos.mpr (scale_pos hg y)) ((hh n y).2.1 _),?_⟩
  · simp only [samples,sample,scale_period hg y,scaled_periodic hg y]
  obtain ⟨y,hy⟩ := hg.k_min
  obtain ⟨z,hz⟩ := hg.k_max
  have hy' := scale_pos hg y
  have hz' := scale_pos hg z
  refine ⟨scale g y,hy',fun i j => ?_⟩
  obtain ⟨C,hC,hb⟩ := SectionJets.uniform hc i j
  refine ⟨√(scale g z)*(scale g z^(i+j)*C),by positivity,fun n t p => ?_⟩
  exact zoom_estimate (hh n t).1 hC (hb _ _ (best hc n _).chosen) hy'
    (third_mono (hg.pos y) (hy t)) (third_mono (hg.pos t) (hz t)) p

lemma Family.subseq {T : ℝ} {F : ℕ → ℝ → Field} (hf : Family T F) (σ : ℕ → ℕ) :
    Family T (F ∘ σ) := by
  refine ⟨fun n => hf.period _,fun n => hf.smooth _,fun n => hf.pos _,?_⟩
  obtain ⟨a,ha,hb⟩ := hf.estimates
  refine ⟨a,ha,fun i j => ?_⟩
  obtain ⟨C,hC,hb⟩ := hb i j
  exact ⟨C,hC,fun n => hb _⟩

end Tangential.SectionSample
