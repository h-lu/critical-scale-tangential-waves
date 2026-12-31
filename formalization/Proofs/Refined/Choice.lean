module
public import Proofs.ThreeModes.Window

/-! Growth rates with a prescribed upper excess at zero and prescribed smallness off zero. -/
@[expose] public noncomputable section
namespace Tangential.Refined
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap GrowthRate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {σ τ H ξ T : Line} {σₙ : ℕ → Line}
  {B ε K L a d t y h : ℝ} {Y S : Steps} {U : Solutions}

lemma valid (hc : c.Planar) (hσ : Choice c σ) : ModeWeight.Rate c σ := by
  refine ⟨hσ.cont,hσ.pos,?_⟩
  intro W R hu hr
  change ∀ η ∈ Icc (0:ℝ) 1, ∀ v, WeakZero c W R η v →
    GrowingODE.Controlled v.1.1 (fun z => σ (c.stress W 0)*|z|) →
    ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η (σ (c.stress W 0))
  rcases matched_unit hc hu with rfl|rfl|⟨_,Z,hZ⟩
  · rw [show c.stress 0 0 = 0 by simp [Cells.stress]]
    exact GrowingLine.zero hc.1 hσ.upper R hr
  · exact GrowingLine.lower hc.1 hσ.lower R hr
  have hw := ((hc.1.matched_iff _).mp hu).resolve_left (by
    rintro rfl
    obtain ⟨s,z,t,h⟩ := hZ.varies
    exact h rfl)
  exact GrowingLine.varying hc hσ hw hZ.varies R hr

lemma narrow (hc : c.Planar) (hε : 0 < ε) :
    ∃ σ, Choice c σ ∧ σ 0 < first c + ε ∧ ∀ H ≥ ε, σ H < ε := by
  obtain ⟨D,hD,hg⟩ := GrowthGap.global hc
  obtain ⟨ν,hν,hn⟩ := upper_rate hc.1 (lt_add_of_pos_right (first c) hε)
  obtain ⟨e,he,hh⟩ := ends hc hν hD
  obtain ⟨d,hd,hlt⟩ := lower_rate hc.1
    (lt_min (lt_min ((first_pos hc.1).trans hν.1) (sqrt_pos.mpr hD)) hε)
  obtain ⟨hl₀,hdε⟩ := lt_min_iff.mp hlt
  obtain ⟨hl,hs⟩ := lt_min_iff.mp hl₀
  obtain ⟨σ,hsig,hpos,_,_,hu,hlow,hb,heq⟩ := line_rates
    (lt_min (lt_min he hε) hc.1.hStar_pos) (min_le_right ..) hν hd hl.le
  refine ⟨σ,⟨hsig,hpos,hu.symm ▸ hν,hlow.symm ▸ hd,fun H => (hb H).trans_eq hu.symm,
    fun W R hw hv hr => ?_⟩,hu.trans_lt hn,fun H hH => ?_⟩
  · have hg' := hg W R hw hv hr
    rcases lt_or_ge (c.stress W 0) e with hi|hi
    · exact (hh W R hw hv hr hg' hi).mono (hb _)
    rw [heq _ ((min_le_left ..).trans ((min_le_left ..).trans hi))]
    exact allows_const hg' hd.1.le (by nlinarith [sq_sqrt hD.le,hd.1])
  rw [heq _ ((min_le_left ..).trans ((min_le_right ..).trans hH))]
  exact hdε

theorem family (hc : c.Planar) :
    ∃ σₙ : ℕ → Line, (∀ n, Choice c (σₙ n)) ∧
      Tendsto (fun n => σₙ n 0) atTop (𝓝 (first c)) ∧
      ∀ z ∈ Ioc 0 c.HStar, Tendsto (fun n => σₙ n z) atTop (𝓝 0) := by
  choose σₙ hσ hz hp using fun n => narrow hc (rate_pos n)
  refine ⟨σₙ,hσ,?_,fun z h => ?_⟩
  · have hl := rate_lim.const_add (first c)
    rw [add_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => (hσ n).upper.1.le) (fun n => (hz n).le)
  obtain ⟨h,he⟩ := h
  ·
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rate_lim
      (Eventually.of_forall fun n => ((hσ n).pos _ ⟨h.le,he⟩).le) ?_
    filter_upwards [rate_lim.eventually (ge_mem_nhds h)] with n hn
    exact (hp n z hn).le

end Tangential.Refined
