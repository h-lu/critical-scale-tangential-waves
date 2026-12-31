module
public import Proofs.CapDrift.Bounds

/-! Uniform quadratic phase drift along every sufficiently close projected PDE solution. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

variable {z₀ : ℝ → Pt}

lemma small (hu : CapProject.Regular d h f) (hh : d.Valid h)
    (hz : d.approx.Projected g h I₀ r f z₀) (t : ℝ) :
    ‖CapProject.read d h f t - sheet d h (base h t (z₀ t))‖ ≤ r := by
  have ht := (hz.2.2 t).1
  exact (compare (hu.square t) (sheet_sq hh (in_zone (h*t) ht.1.le))).1.trans ht.2.2.1.le

theorem quadratic (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ D > 0, ∀ n : ℕ, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ C, Control d h C → ∀ r ≤ radius C, ∀ f, CapField.Bounded g A B h f →
      ∀ I e z₀, Path d I r e h f z₀ → ∀ t, ∀ η ≤ 1,
        (∀ s, |(gap d h f t (z₀ t)).1 s| ≤ η) →
          mag (deviation d h z₀ t) ≤ D*η^2 + K*h^n := by
  obtain ⟨X,hX,hx⟩ := source_est d hl hb ex
  obtain ⟨Y,hY,hy⟩ := source_est d hl hb ey
  refine ⟨4*(X+Y),by positivity,fun n => ?_⟩
  obtain ⟨L,hL,hl'⟩ := hx n
  obtain ⟨M,hM,hm⟩ := hy n
  refine ⟨4*(L+M),by positivity,?_⟩
  filter_upwards [hl',hm,CapField.upper_sol d,good d] with h ha hb' hs hg C hc r hr f hf I e z₀ hz t η ht hu
  have hv := hc.valid
  have hp := hv.1
  have hs' := hf.smooth d.geo hs
  have hw := hz.projected
  have he := (small (CapField.regular hv hs') hv hw t).trans hr
  have h₀ := (hw.2.2 t).1.1.le
  have h₁ := ha f hf t _ h₀ η ht hu
  have h₂ := hb' f hf t _ h₀ η ht hu
  have h₃ : 0 ≤ X*η^2 + L*h^n := by positivity
  have h₄ : 0 ≤ Y*η^2 + M*h^n := by positivity
  apply (variation_est hc hs' hw.1 h₀ hz.zero he).trans
  rw [variation_rot,scalar_eq hv hs' hg h₀ (q:=ey) rfl rfl (hz.zero t),
    scalar_eq hv hs' hg h₀ (q:=ex) rfl rfl (hz.zero t),Prod.norm_def,norm_neg,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (max_le (h₂.trans (le_add_of_nonneg_left h₃))
    (h₁.trans (le_add_of_nonneg_right h₄))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  ring

end Tangential.CapDrift
