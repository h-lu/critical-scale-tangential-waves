module
public import Proofs.PulseFull
public import Proofs.Nodal.Wave

/-! Simultaneous choice of variational waves on the open range,
including the least period and the count on a single cylinder. -/
public noncomputable section
namespace Tangential

theorem exists_variational_family :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line) (B₂ : ℝ) (Q : Field) (W : ℝ → Field),
      ∀ L k : Line,
        let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,W,B₂,L,k⟩
        c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ c.PulseStatement ∧
        ∀ T, c.LStar < T → Variational V T (W T) ∧ Wave V (W T) T ∧
          Centered (W T) ∧ Least (W T) T ∧
          (∀ s t, shift (W T) s = shift (W T) t ↔ SameAngle T s t) ∧
          ∀ s, Count ℝ (Negative (some T) (c.U (shift (W T) s))) 1 := by
  classical
  obtain ⟨V,U,a,μ,φ,φplus,B,Q,h⟩ := exists_lines_pulse
  let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,0,B,0,0⟩
  have hc : c.Lines := (h 0 0 0).1
  choose f hf using fun T (ht : c.LStar < T) => hc.variational_wave hc.rank_bounds ht
  let W : ℝ → Field := fun T => if ht : c.LStar < T then f T ht else 0
  refine ⟨V,U,a,μ,φ,φplus,B,Q,W,fun L k => ?_⟩
  obtain ⟨hl,hr,ha,hq⟩ := h W L k
  refine ⟨hl,hr,ha,hq,fun T ht => ?_⟩
  obtain ⟨hv,hw⟩ := hf T ht
  have he : W T = f T ht := dite_eq_left ht
  rw [he]
  exact ⟨hv,hw,hw.centered hc.isUpper,hw.least,hw.least.shift_iff,fun s =>
    (hv.rotate hc s).index hc⟩

end Tangential

