module
public import Proofs.Interface.Flux

public noncomputable section
namespace Tangential.Support
open Set

/-- (8.1), (9.3) and the coefficient from (2.6). -/
theorem initial_frequency : ∃ (c : Cells) (Z₀ Z₄ : Line), c.CellTheory ∧
    c.ZEquation 0 Z₀ ∧ c.ZEquation 4 Z₄ ∧
    let d := c.cubic Z₀ Z₄
    0 < d ∧ HasDerivAt c.k (-d/c.a) 0 ∧
    ∀ g : Geometry, g.Admissible →
      (∀ y, HasDerivAt (g.K₀ c y) (-d/(g.κ y*c.a)) 0) ∧
      HasDerivAt (g.D₀ c) ((-d/c.a) * ∫ y in (0 : ℝ)..g.ell, (g.κ y)⁻¹) 0 ∧
      deriv (g.D₀ c) 0 < 0 ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y, ∀ I ∈ Ico 0 (g.Imax c),
        let F := fun x : Pt => g.Wpath c ρ y x.1 x.2 I
        g.Kpath c (ρ,y,I) * sqMass (slab tau) (dy F) / tau = I := by
  obtain ⟨c,F,P,h⟩ := action_data
  obtain ⟨p,q,hp,hq,h₀,h₁⟩ := h.lines.cubic_bound
  have hd := h.cubic_slope hp hq (h₀.trans_le h₁)
  refine ⟨c,p,q,h.theory,hp,hq,h₀.trans_le h₁,hd,fun g hg => ⟨?_,?_,hg.initial_neg h,
    fun _ hr y _ hi => hg.flux h hr y hi⟩⟩
  · intro y
    have ha : AnalyticAt ℝ c.k (g.jy y 0) := by
      rw [Geometry.jy,zero_div]
      exact h.localLaw.analytic
    have he := hg.K_deriv y ha
    rw [Geometry.jy,zero_div,hd.deriv,div_div,mul_comm c.a] at he
    exact he
  simpa only [hd.deriv] using hg.initial_D h

end Tangential.Support
