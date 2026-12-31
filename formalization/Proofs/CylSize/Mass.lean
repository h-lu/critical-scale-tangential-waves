module
public import Proofs.CylSize.Dual

/-! A linear lower bound for phase mass, uniform also at zero action. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylColumns CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {v : Pt} {C D T : ℝ} {f k : Field}


theorem lower (d : Built g c A I₀) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n →
      ∀ δ, a * (g.ell/h) ≤ sqMass (slab (g.ell/h)) (E d h ρ I δ et) := by
  obtain ⟨C,hC,hb⟩ := uniform d
  have hv := factor_pos
  refine ⟨1/(4*(C+C)^2*volumeFactor),by positivity,?_⟩
  filter_upwards [hb,area_estimate d] with h hh ha ρ I n z δ
  have b := hh ρ I z.toPath
  have hp := b.probe_bound δ (v:=er) (.inl rfl)
  have h1 := hp.l2 (b.probe_cont z δ er) (g.ell/h)
  have h2 := (b.fields δ et (.inr rfl)).1.l2 (E_reg z.toPath δ et).continuous (g.ell/h)
  have hh' := integrate_slice z.length (W_int z.toPath b δ _) (ha ρ I z.toPath δ)
  rw [test_id z b] at hh'
  exact cauchy_lower z.length h1 h2 hp (by positivity) (by linarith only [hh'])

theorem long_size (d : Built g c A I₀) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n →
      0 < I → ∀ δ,
        a * (g.ell/h) ≤ sqMass (slab (g.ell/h)) (d.approx.longPsi h ρ I δ) ∧
        Bound C (d.approx.longPsi h ρ I δ) ∧
        L2Cell (some (g.ell/h)) (d.approx.longPsi h ρ I δ) := by
  obtain ⟨C,hC,hb⟩ := uniform d
  obtain ⟨a,ha,hl⟩ := lower d
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [hb,hl] with h hc hm ρ I n z hi δ
  rw [long_psi z.toPath hi]
  have he := ((hc ρ I z.toPath).fields δ et (.inr rfl)).1
  exact ⟨hm ρ I n z δ,he,he.l2 (E_reg z.toPath δ et).continuous _⟩

end Tangential.CylSize
