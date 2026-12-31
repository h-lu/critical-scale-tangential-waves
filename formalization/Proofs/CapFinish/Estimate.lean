module
public import Proofs.CapLimit.Absorb

/-! Joint all-orders estimates for position and the coordinate equation with one fixed threshold. -/
@[expose] public noncomputable section
namespace Tangential.CapFinish
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapDrift CapSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D e ε η I₁ l R : ℝ} {f u : Field} {z : ℝ → Pt} {Y : Coordinates}

lemma drift_mono (he : e ≤ l) (hh : d.approx.DriftBound g h e f z) :
    d.approx.DriftBound g h l f z :=
  fun t => ⟨(hh t).1.trans he,fun s => ((hh t).2 s).trans he⟩

theorem estimates (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ R > 0, Flat fun e h => ∀ f z, Sample d B h f z → amplitude d h f z ≤ R →
      d.approx.DriftBound g h e f z := by
  obtain ⟨R,hR,ha⟩ := absorbed d hl hb
  obtain ⟨D,hD,hd⟩ := quadratic d hl hb
  refine ⟨R,hR,PhaseBound.real_orders (fun {_ _ _} hab ht f z hw hr =>
    drift_mono hab (ht f z hw hr)) ?_⟩
  intro n
  obtain ⟨K,hK,hk⟩ := hd n
  refine ⟨D+K+1,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [ha n,hk] with h he hh f z w hr t
  have hh' := he f z w hr
  have hp := w.valid.1
  have hh'' : amplitude d h f z ^ 2 ≤ h^n := by
    rw [sq]
    exact (mul_le_of_le_one_right w.nonneg w.upper).trans hh'
  obtain ⟨C,r,I,a,hc,hr',hz⟩ := w.projected
  refine ⟨(hh C hc r hr' f w.bounded I a z hz t _ w.upper (w.le t)).trans ?_,fun s =>
    ((w.le t s).trans hh').trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hh'' hD.le,pow_pos hp n]
  exact le_mul_of_one_le_left (by positivity) (by linarith only [hD,hK])

end Tangential.CapFinish
