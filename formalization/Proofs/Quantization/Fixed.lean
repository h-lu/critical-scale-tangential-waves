module
public import Proofs.Quantization.Index

/-! Reduction of the fixed-band assertions to the three trace estimates. -/
@[expose] public noncomputable section
namespace Tangential.Waves
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Quantized Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

variable {F A : ℝ → Field} {T : Line}

/-- The trace estimates on compact positive action intervals near zero.
The action threshold is chosen before the power cutoff. -/
def BandTraces (b : Waves) (g : Geometry) (A : ℝ → Field) (L : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ m ∈ Ioo (0:ℝ) r, ∀ P : ℝ, 0 < P →
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, b.Root g L P h n I →
      I ∈ Icc m r → ∀ δ, b.Critical g A h n I δ →
        let u := b.u A h n I δ
        (∀ y, u (g.γ y) < g.p (g.γ y)) ∧ Maxima (g.trace (b.w h n I δ)) g.ell n ∧
        ∃ y, a ≤ |deriv (g.trace (u-g.m)) y|

theorem fixed_band (hc : ActionData c F T) (hg : g.Admissible)
    (hl : L ∈ Ioo 0 (g.Imax c)) (hr : b.p.Realization g c A L)
    (hx : ∀ P : ℝ, 0 < P → b.ExactWaves g A L P)
    (ht : b.BandTraces g A L) : b.FixedBand g c A L := by
  obtain ⟨r,hr',ht⟩ := ht
  obtain ⟨d,a,C,hd,ha,hC,hN⟩ := admissions hr.2.2.2.2 hg hl.1
  obtain ⟨D,hD,he⟩ := hr.phase_zero hg hc hl
  refine ⟨min d (min (r*a) (r*C)),lt_min hd (lt_min (mul_pos hr' ha) (mul_pos hr' hC)),?_⟩
  intro d₁ d₂ h₁ h₂ hu P hp
  obtain ⟨hd',hu⟩ := lt_min_iff.mp hu
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu
  have hm : d₁/C ∈ Ioo 0 r :=
    ⟨div_pos h₁ hC,(div_lt_iff₀ hC).mpr (h₂.trans hu₂)⟩
  obtain ⟨t,ht',ht⟩ := ht _ hm P hp
  obtain ⟨s,_,hs⟩ := (hx P hp).1
  have hN := hN d₁ d₂ h₁ h₂ hd' P hp
  have hI {I : ℝ} (h : I ∈ Icc (d₁/C) (d₂/a)) : I ∈ Icc (d₁/C) r :=
    ⟨h.1,h.2.trans ((div_lt_iff₀ ha).mpr hu₁).le⟩
  have hD' : 1 ≤ D/π + 1 := le_add_of_nonneg_left (div_nonneg hD.le pi_pos.le)
  constructor
  · refine ⟨t,D/π+1,ht',one_pos.trans_le hD',small_iff.mpr ?_⟩
    filter_upwards [hN,ht,small_iff.mp hs,small_iff.mp he,self_mem_nhdsWithin]
      with h hN ht hs he hh
    refine ⟨hN.1,hN.2.1.trans hD',?_⟩
    intro n hn
    refine ⟨(hN.2.2 n hn).1,?_⟩
    intro I hi δ hδ
    obtain ⟨hsg,hmax,hder⟩ := ht n I hi (hI ((hN.2.2 n hn).2 I hi)) δ hδ
    obtain ⟨_,_,_,_,hw,_⟩ := (hs n I hi).2 δ hδ
    obtain ⟨i,hind,hclose⟩ := hw.index hi.1
    exact ⟨hsg,hmax,hder,i,hind,hclose.trans hD',index_bound hh he hclose⟩
  · intro B _ M _ θ hθ
    apply small_iff.mpr
    filter_upwards [hN,ht,exclude_layer hg ht' B M hθ.2] with h hN ht hl n hn I hi δ hδ
    exact hl _ (ht n I hi (hI ((hN.2.2 n hn).2 I hi)) δ hδ).2.2

end Tangential.Waves
