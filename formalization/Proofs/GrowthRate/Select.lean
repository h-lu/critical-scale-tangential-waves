module
public import Proofs.GrowthRate.Wide
public import Proofs.GrowingLine.Cases

/-! A single continuous choice of the growth exponent meeting both line constraints and the weighted inequalities on every varying cell. -/
@[expose] public noncomputable section
namespace Tangential.GrowthRate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap

variable {c : Cells} {ν : ℝ}

structure Choice (c : Cells) (σ : Line) : Prop where
  cont : ContinuousOn σ (Icc 0 c.HStar)
  pos : ∀ H ∈ Icc 0 c.HStar, 0 < σ H
  upper : UpperRate c (σ 0)
  lower : LowerRate c (σ c.HStar)
  le : ∀ H, σ H ≤ σ 0
  allows : ∀ W R, PositiveCell c.upper W → Varies W → Direction c W R →
    Allows c W R (σ (c.stress W 0))

lemma ends (hc : c.Planar) (hu : UpperRate c ν) {d : ℝ} (hd : 0 < d) :
    ∃ e > 0, ∀ W R, PositiveCell c.upper W → Varies W → Direction c W R →
      Coercive c W R d → c.stress W 0 < e → Allows c W R ν := by
  obtain ⟨F,P,hp⟩ := hc.1.valley_path
  have ht := wide hc hu hd
  obtain ⟨e,he,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hp.length_zero.eventually ht)
  refine ⟨e,he,fun W R hw hv hr h hs => ?_⟩
  obtain ⟨X,A,a,hX,hA,rfl,rfl⟩ := representative hc
    ((hc.1.matched_iff _).mpr (.inr hw)) hv hr
  rw [hc.1.stress_shift (hX.cell hc)] at hs
  rcases hX with rfl|⟨T,hT⟩
  · obtain ⟨L,hL⟩ := ht.exists
    exact hL c.Q A (.inr rfl) hA a h
  obtain ⟨hi,_,heq⟩ := hp.all_waves hT
  have hw' : WaveEnd c (c.lengthH F P (c.stress X 0)) X := .inl (heq ▸ hT)
  exact hh ⟨hi.1,hs⟩ X A hw' hA a h

theorem choose (hc : c.Planar) : ∃ σ, Choice c σ := by
  obtain ⟨D,hD,hg⟩ := GrowthGap.global hc
  obtain ⟨ν,hν,_⟩ := upper_rate hc.1 (admissible hc.1)
  obtain ⟨e,he,hh⟩ := ends hc hν hD
  obtain ⟨d,hd,hlt⟩ := lower_rate hc.1 (lt_min ((first_pos hc.1).trans hν.1) (sqrt_pos.mpr hD))
  obtain ⟨hl,hs⟩ := lt_min_iff.mp hlt
  obtain ⟨σ,hsig,hpos,_,_,hu,hlow,hb,heq⟩ := line_rates
    (lt_min he hc.1.hStar_pos) (min_le_right ..) hν hd hl.le
  refine ⟨σ,hsig,hpos,hu.symm ▸ hν,hlow.symm ▸ hd,fun H => (hb H).trans_eq hu.symm,
    fun W R hw hv hr => ?_⟩
  have hg' := hg W R hw hv hr
  rcases lt_or_ge (c.stress W 0) e with hi|hi
  · exact (hh W R hw hv hr hg' hi).mono (hb _)
  rw [heq _ ((min_le_left ..).trans hi)]
  exact allows_const hg' hd.1.le (by nlinarith [sq_sqrt hD.le,hd.1])

end Tangential.GrowthRate

