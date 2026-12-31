module
public import Proofs.GrowthGap.Scale

/-! Centered representatives of all nonconstant matched cells in the two coordinate systems. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {W R X : Field}

def Base (c : Cells) (X : Field) := X = c.Q ∨ ∃ T, Wave c.upper X T

lemma pulse (hc : c.Planar) : Pulse c.upper c.Q :=
  ((hc.2.2.2.1.2.1 _).mpr rfl).1

lemma Base.cell (h : Base c X) (hc : c.Planar) : PositiveCell c.upper X := by
  rcases h with rfl|⟨_,h⟩
  · exact (pulse hc).1
  exact h.1

lemma Base.even (h : Base c X) (hc : c.Planar) : EvenZ X := by
  rcases h with rfl|⟨_,h⟩
  · exact hc.2.2.2.1.2.2.1
  exact h.2.2.2.1

lemma Base.unit (h : Base c X) (hc : c.Planar) : ∃ A, UnitFrame X A := by
  rcases h with rfl|⟨_,h⟩
  · exact unit_pulse hc.1 hc.2.2.2.1
  exact unit_wave hc.1.isUpper h

lemma Base.range (h : Base c X) (hc : c.Planar) (a : ℝ) :
    c.stress (shift X a) 0 ∈ Ico 0 c.HStar := by
  rw [hc.1.stress_shift (h.cell hc)]
  rcases h with rfl|⟨T,h⟩
  · rw [hc.1.pulse_stress _ (pulse hc)]
    exact ⟨le_rfl,hc.1.hStar_pos⟩
  obtain ⟨F,P,hp⟩ := hc.1.valley_path
  exact Ioo_subset_Ico_self (hp.all_waves h).1

lemma representative (hc : c.Planar) (hw : Matched (c.U W)) (hv : Varies W)
    (hr : Direction c W R) : ∃ X A a, Base c X ∧ UnitFrame X A ∧
      W = shift X a ∧ R = rescaled c (shift A a) := by
  have he : ∃ X a, Base c X ∧ W = shift X a := by
    rcases matched_cases hc hw with h|h|⟨a,he⟩|⟨L,hL,a,he⟩
    · obtain ⟨s,t,z,hn⟩ := hv
      exact (hn (by rw [h]; rfl)).elim
    · obtain ⟨s,t,z,hn⟩ := hv
      exact (hn (by rw [h]; rfl)).elim
    · exact ⟨_,a,.inl rfl,he⟩
    exact ⟨_,a,.inr ⟨L,(hc.2.2.2.2.1.1 L hL).1⟩,he⟩
  obtain ⟨X,a,hX,rfl⟩ := he
  obtain ⟨A,hA⟩ := hX.unit hc
  have hs := (hX.cell hc).smooth hc.1.isUpper
  exact ⟨X,A,a,hX,hA,rfl,hr.unique ((hA.shift hs a).direction hc.1 (smooth_shift hs a)) hc hw⟩

lemma slow (hc : c.Planar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W R, Matched (c.U W) → Varies W → Direction c W R →
      c.HStar-δ < c.stress W 0 → ∀ z, size (dy R) z ≤ ε := by
  obtain ⟨δ,hδ,hs⟩ := SmallAxis.uniform hc.1 (div_pos hε hc.1.unitScale_pos)
  refine ⟨min δ c.HStar,lt_min hδ hc.1.hStar_pos,fun W R hw hv hr ht z => ?_⟩
  obtain ⟨X,A,a,hX,hA,rfl,rfl⟩ := representative hc hw hv hr
  rw [hc.1.stress_shift (hX.cell hc)] at ht
  rw [motion hc.1 (hA.smooth.differentiable (by simp))]
  rcases hX with rfl|⟨T,hT⟩
  · rw [hc.1.pulse_stress _ (pulse hc)] at ht
    linarith [min_le_right δ c.HStar]
  rw [mul_comm]
  exact ((lt_div_iff₀ hc.1.unitScale_pos).mp (hs hT (by linarith [min_le_left δ c.HStar]) A hA _)).le

end Tangential.GrowthGap

