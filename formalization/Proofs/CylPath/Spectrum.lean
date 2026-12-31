module
public import Proofs.CylPath.Potential

/-! The exact R2 classical spectrum on every sufficiently long quantized cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

theorem systems (d : Built g c A I₀) :
    ∃ L > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → ∀ δ,
      ∃ S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ), S.offset = L := by
  obtain ⟨a,b,L,ha,hb,hl,hh⟩ := uniform_shift d
  let r := ((1 + (b + 2)*a⁻¹)*32)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : (1+(b+2)*a⁻¹)*(16*r) < 1 := by
    unfold r
    have hp : 0 < 1+(b+2)*a⁻¹ := by positivity
    field_simp
    norm_num
  refine ⟨L,hl,?_⟩
  filter_upwards [hh,small_metric d hr,bg_smooth d] with h hu hm hs ρ I n u δ
  exact CylForm.exists_system d.act.lines u.length (met_smooth d u.pos ρ)
    (u.pot_smooth (hs ρ u.slope) δ) ha hb (hu ρ I u.toPath δ) (hm ρ u.slope) he

theorem ordered (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → ∀ δ,
      let m := d.approx.longMass g h ρ
      let q := d.approx.longQ g c A h ρ I δ
      let D := CellForm (some (g.ell/h))
      Ordered D m q (d.approx.longMode g c A h ρ I δ) (level D m q) := by
  obtain ⟨_,_,hh⟩ := systems d
  filter_upwards [hh] with h hs ρ I n u δ
  obtain ⟨S,_⟩ := hs ρ I n u δ
  obtain ⟨r⟩ := S.resolution
  exact r.ordered

end Tangential.CylPath
