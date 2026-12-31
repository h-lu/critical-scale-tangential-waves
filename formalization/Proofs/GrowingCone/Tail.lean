module
public import Proofs.GrowingSym.Tame
public import Proofs.RankFull
public import Proofs.Data.Reverse

/-! The certified endpoint test persists for small nonnegative normalized sections. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

variable {c : Cells} {g : Line} {w : Field}

lemma zero_pairing (v : LineJet) : Rank.pairing 0 v = 0 := by simp [Rank.pairing]

lemma small_test (hc : c.Lines) (hg : Rank.Nice g)
    (hp : ∀ s, 0 ≤ g s) (hb : ∀ s, g s ≤ 1/500) : RankTest c.V g (3/2) 0 := by
  have hr := (Rank.extremes hc).2.1
  refine ⟨hr.1,?_,fun v hv he => ?_⟩
  · have hi : 0 ≤ Rank.pairing g Rank.e :=
      integral_nonneg fun x => mul_nonneg (hp x) (sq_nonneg _)
    have hu := hr.2.1
    erw [Rank.e_weight.eval hc Rank.zero_nice,zero_pairing] at hu
    erw [Rank.e_weight.eval hc hg]
    linarith only [hu,hi]
  have hu := hr.2.2 v hv he
  have hh := Rank.weighted hv
  have hi : Rank.pairing g v ≤ 1/500*lineMass univ v := by
    simp only [Rank.pairing,lineMass,Measure.restrict_univ]
    rw [← integral_const_mul]
    exact integral_mono (hh.mul hg) (hh.sq.const_mul _) fun s =>
      mul_le_mul_of_nonneg_right (hb s) (sq_nonneg _)
  rw [hh.eval hc Rank.zero_nice,zero_pairing] at hu
  rw [hh.eval hc hg]
  linarith only [hu,hi]

def SmallEnds (w : Field) := ∃ B : ℝ, ∀ z : ℝ, B ≤ |z| → ∀ s, w (s,z) ≤ 1/500

lemma SmallEnds.rev (h : SmallEnds w) : SmallEnds (Data.rev w) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun z hz => hB (-z) (by rwa [abs_neg])⟩

lemma small_pulse (hc : c.Planar) (x : ℝ) : SmallEnds (c.normalized (shift c.Q x)) := by
  have he := ((hc.2.2.2.1.1 _).mp (GrowthGap.pulse hc)).2
  have hd := hc.1.v₀_pos
  have hs := hc.1.unitScale_pos
  obtain ⟨R,hR⟩ := he (c.v₀/500) (by positivity)
  refine ⟨(R+|x|)/c.unitScale,fun z hz s => ?_⟩
  have ht : R ≤ mag (c.unitScale*s,c.unitScale*z+x) := by
    apply le_trans _ (snd_le_mag _)
    have hl := abs_sub_abs_le_abs_sub (c.unitScale*z) (-x)
    rw [sub_neg_eq_add,abs_neg,abs_mul,abs_of_pos hs] at hl
    linarith only [hl,(div_le_iff₀ hs).mp hz]
  rw [Cells.normalize_eq,Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hd]
  exact ((le_abs_self _).trans (hR _ ht).le).trans_eq (by ring)

end Tangential.GrowingCone

