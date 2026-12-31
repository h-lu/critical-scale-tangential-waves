module
public import Proofs.CapFinish.Estimate

/-! One coordinate map for the two input alternatives, with a strict interior action margin. -/
@[expose] public noncomputable section
namespace Tangential.CapFinish
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open Tangential.Geometry PhaseBuild CapDrift CapSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D e ε η I₁ l R : ℝ} {f u : Field} {z : ℝ → Pt} {Y : Coordinates}

structure Selection (d : Built g c A I₀) (I₁ I B : ℝ) where
  ε : ℝ
  η : ℝ
  r : ℝ
  D : ℝ
  Y : Coordinates
  eps : 0 < ε
  eta : 0 < η
  rad : 0 < r
  bound : 0 < D
  captured : d.approx.Captured g A I₀ I₁ B ε η r Y
  uniform : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, d.approx.CloseSection g A I₁ B ε η h u →
    CapField.Bounded g A D h (deficit A h u) ∧ ∀ t, action (Y h u t) < I

set_option maxHeartbeats 500000 in
theorem select (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hi : 0 ≤ I₁) (hi' : I₁ < I) (ht : I ≤ I₀) : Nonempty (Selection d I₁ I B) := by
  obtain ⟨D,hD,hd⟩ := CapClose.alternatives d hl hb hi
  obtain ⟨R,hR,hs⟩ := estimates d hl hD
  obtain ⟨e,he,he'⟩ := CapClose.pointwise d hD (lt_min one_pos hR)
  obtain ⟨C,r,hC,hr,hr',hp⟩ := CapProject.paths d hi' ht
  obtain ⟨ε,hε,hp'⟩ := hp e he
  obtain ⟨η,hη,hd'⟩ := hd ε hε
  let Y : Coordinates := fun h u => Classical.epsilon
    (CapProject.Path d I r e h (deficit A h u))
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, d.approx.CloseSection g A I₁ B ε η h u →
      CapProject.Path d I r e h (deficit A h u) (Y h u) ∧
      Sample d D h (deficit A h u) (Y h u) ∧ amplitude d h (deficit A h u) (Y h u) ≤ R := by
    filter_upwards [he',hp',hd',CapField.upper_sol d] with h h₁ h₂ h₃ ha u hu
    obtain ⟨hf,hf'⟩ := h₃ u hu
    have hc := hf.smooth d.geo ha
    have hz : CapProject.Path d I r e h (deficit A h u) (Y h u) :=
      Classical.epsilon_spec (h₂.2 _ (CapField.regular h₂.1.valid hc) hf')
    have hh (x : Pt) : height d h (deficit A h u) (Y h u) x ≤ min 1 R :=
      h₁ _ hf x.1 _ ((hz.action_lt _).le.trans ht) (hz.small x.1) x.2
    exact ⟨hz,⟨hf,hc,⟨C,r,I,e,h₂.1,hr'.le,hz⟩,fun x => (hh x).trans (min_le_left ..)⟩,
      (amplitude_le hh).trans (min_le_right ..)⟩
  refine ⟨⟨ε,η,r,D,Y,hε,hη,hr,hD,⟨Wall.small_iff.mpr ?_,?_⟩,?_⟩⟩
  · filter_upwards [hm] with h hh u hu using (hh u hu).1.projected
  · intro m hm'
    obtain ⟨K,hK,hk⟩ := hs m hm'
    refine ⟨K,hK,Wall.small_iff.mpr ?_⟩
    filter_upwards [hm,Wall.small_iff.mp hk] with h hh hk u hu
    exact hk _ _ (hh u hu).2.1 (hh u hu).2.2
  filter_upwards [hm] with h hh u hu using ⟨(hh u hu).2.1.bounded,(hh u hu).1.action_lt⟩

theorem capture (d : Built g c A I₀) (hl : g.Localization c A) :
    d.approx.Capture g A I₀ := by
  intro I₁ hi B hb
  obtain ⟨m⟩ := select d hl hb hi.1.le hi.2 le_rfl
  exact ⟨m.ε,m.η,m.r,m.eps,m.eta,m.rad,m.Y,m.captured⟩

end Tangential.CapFinish
