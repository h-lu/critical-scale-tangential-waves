module
public import Proofs.CylReturn.Return

/-! All-order control relative to the actual gap scale on the quantified action range. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


lemma smaller (h₀ : 0 < I₀) (hC : 0 < C) (he : 0 < e) (P : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I ∈ Icc (h^P) I₀, C*h^(P+2+1) < e*gapScale h I := by
  filter_upwards [Wall.Jet.small_one,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < e/(1+I₀)^2/C by positivity))] with h hh hh' I hi
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (scale_lower hh hi) he.le)
  rw [Real.rpow_add hh.1,Real.rpow_one]
  convert mul_lt_mul_of_pos_right ((lt_div_iff₀' hC).mp hh') (Real.rpow_pos_of_pos hh.1 (P+2))
    using 1 <;> ring

lemma small_error (d : Built g c A I₀) (hP : 0 < P) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I → h^P ≤ I → ∀ δ v, v = er ∨ v = et →
      Bound (e*gapScale h I) (error d h ρ I δ v) ∧
      L2Cell (some (g.ell/h)) (error d h ρ I δ v) := by
  have hflat : Flat fun ε h => ∀ ρ I, CylPath.Path d h ρ I → ∀ δ v, v = er ∨ v = et →
      Bound ε (error d h ρ I δ v) := by
    apply PhaseBound.real_orders (fun {_ _ _} hl H ρ I z δ v hv => (H ρ I z δ v hv).mono hl)
    intro m
    obtain ⟨C,hC,hb⟩ := error_estimate d m
    exact ⟨C,hC,Wall.small_iff.mpr hb⟩
  obtain ⟨C,hC,hb⟩ := hflat (P+2+1) (by positivity)
  filter_upwards [Wall.small_iff.mp hb,smaller d.range.1 hC he P,CylQuasi.error_cont d]
    with h hr hs hc ρ I z hi δ v hv
  have hh := hr ρ I z δ v hv
  exact ⟨hh.mono (hs I ⟨hi,z.act.2⟩).le,hh.l2 (hc ρ I z δ v) _⟩

theorem uniform (d : Built g c A I₀) (hP : 0 < P) (hD : 0 < D) :
    ∃ R > 0, ∀ e > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I →
      ∀ δ (S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)) f u,
        CylQuasi.Source S f u → Smooth (g.ell/h) f →
        sqMass (slab (g.ell/h)) f ≤ D^2*(g.ell/h) →
        sqMass (slab (g.ell/h)) u ≤ (D*(e*gapScale h I))^2*(g.ell/h) →
        moment d h ρ I δ f er 1 = 0 → Response d h ρ I δ f (R*e) := by
  obtain ⟨a,B,ha,hB,hk⟩ := d.margins
  obtain ⟨C,hC,hb⟩ := CylSize.uniform d
  let U := monitor C D
  have hU : 0 < U := by have := factor_pos; unfold U monitor; positivity
  have hT := d.geo.length
  refine ⟨2*U*g.ell+U/(2*a)+(4*U*g.ell+4*U*(2*B)*g.ell^2),by positivity,fun e he => ?_⟩
  filter_upwards [hk,hb,small_error d hP he,regular d] with h ht h₁ h₂ h₃ ρ I n z hp
    δ S f u hf hs hm hl ho
  have hi := (Real.rpow_pos_of_pos z.pos P).trans_le hp
  have hw (t) : twist d h ρ I t ∈ Icc (-(2*B*I)) (-(2*a*I)) := by
    have hh := (ht (ρ,h*t,I) ⟨z.slope,z.act⟩).2
    unfold twist
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hi.le],
      by linarith only [mul_le_mul_of_nonneg_left hh.2 hi.le]⟩
  exact response z (h₁ ρ I z.toPath) h₃ hf hs hi (by positivity) (by positivity) hw hD he.le hm hl
    (h₂ ρ I z.toPath hp δ) ho

end Tangential.CylReturn
