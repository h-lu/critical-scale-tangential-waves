module
public import Proofs.Frozen.Positive

/-! The same action coordinate on every intermediate slope, down to
the pair of independent resonance fields at zero action. -/
public noncomputable section
namespace Tangential
open Set Real
variable {c : Cells} {F : ℝ → Field} {P : Line} {κ : ℝ}

lemma Frozen.zero (h : ActionData c F P) (hk : 0 < κ) (α : ℝ) (v : Field) :
    BoundedJacobi (U c κ 0 α) v ↔
      ∃ a b : ℝ, ∀ p, v p = (κ^(1/6:ℝ)*c.φ (third κ*p.1)) *
        (a*cos (K c κ 0*p.2)+b*sin (K c κ 0*p.2)) := by
  have he : U c κ 0 α =
      third κ^2 • dilate (shift (c.U (liftLine c.w₀)) 0) (third κ) := by
    ext p
    simp only [U,profile,Cells.F,ite_true,third_sq hk,shift_zero,dilate,Cells.U,liftLine,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub]
  have hp := rpow_pos_of_pos hk (1/6:ℝ)
  rw [he,BoundedJacobi.scaled_iff (third_pos hk)]
  simp only [shift_zero,K,h.localLaw.value]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨a,b,rfl⟩ := line_span h.lines hu.slow
    refine ⟨a / κ^(1/6:ℝ),b / κ^(1/6:ℝ),fun p => ?_⟩
    simp only [dilate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,X,Y,
      show third κ*c.kStar*p.2 = c.kStar*(third κ*p.2) by ring]
    field_simp
  rintro ⟨a,b,hv⟩
  refine ⟨_,((cos_field h.lines).smul (κ^(1/6:ℝ)*a)).add
    ((sin_field h.lines).smul (κ^(1/6:ℝ)*b)),?_⟩
  ext p
  simp only [hv,dilate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,X,Y,
    show third κ*c.kStar*p.2 = c.kStar*(third κ*p.2) by ring]
  ring

theorem ActionData.frozen (h : ActionData c F P) (g : Geometry)
    (hg : g.Admissible) : g.FrozenKernel c := by
  intro ρ hr y I hi α v
  have hk := hg.slope_pos hr y
  have hj := hg.path_action h hr y hi
  dsimp only
  split
  · next hp =>
    exact Frozen.positive h ⟨div_pos hp (fourThirds_pos hk),hj.2⟩ hk α v
  next hn =>
    have he := le_antisymm (not_lt.mp hn) hi.1
    subst I
    simp only [Geometry.Kpath,Geometry.Wpath,zero_div]
    exact Frozen.zero h hk α v

theorem Support.frozen_kernel : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → g.FrozenKernel c := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.theory,h.frozen⟩

end Tangential
