module
public import Proofs.CapEmbed.Frozen
public import Proofs.CylPath.Orbit

/-! Injectivity on the closed disk, including the collapsed central orbit. -/
@[expose] public noncomputable section
namespace Tangential.CapEmbed
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ}  {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e : ℝ} {u v : Field} {F : ℝ → Field} {P₀ : Line}
    {X Y : Pt}

variable (d : Built g c A I₀)

lemma cells_equal (hi : I ∈ Icc 0 I₀) (hj : j ∈ Icc 0 I₀)
    (he : frozen d (1,y,polar I α) = frozen d (1,y,polar j β)) :
    cell c (g.jy y I) α = cell c (g.jy y j) β := by
  have hp := (zone_patch d (disk hi y α)).1
  have hq := (zone_patch d (disk hj y β)).1
  have ht := third_pos (d.geo.pos y)
  have hu := twoThirds_pos (d.geo.pos y)
  apply unique_data d.act.lines (cell_good d.act (local_mem d hi _) _) (cell_good d.act (local_mem d hj _) _)
  · have h₁ := pack_equal (d.coeff.regular d.act d.geo 0).family hp hq (congrArg Prod.fst he)
    intro s
    have hh := congrFun h₁ (s / third (g.κ y))
    rw [trace d hi,trace d hj,mul_div_cancel₀ _ ht.ne'] at hh
    exact mul_left_cancel₀ hu.ne' hh
  have h₂ := pack_equal (d.coeff.momentum d.act d.geo 0).family hp hq (congrArg Prod.snd he)
  intro s
  have hh := congrFun h₂ (s / third (g.κ y))
  rw [velocity d hi,velocity d hj,mul_div_cancel₀ _ ht.ne'] at hh
  exact mul_right_cancel₀ ht.ne' (mul_left_cancel₀ hu.ne' hh)

lemma polar_unique (hi : I ∈ Icc 0 I₀) (hj : j ∈ Icc 0 I₀)
    (he : frozen d (1,y,polar I α) = frozen d (1,y,polar j β)) :
    polar I α = polar j β := by
  obtain ⟨h₁,h₂⟩ := cell_unique d.act (local_mem d hi _) (local_mem d hj _)
    (cells_equal d hi hj he)
  have hf := fourThirds_pos (d.geo.pos y)
  have hh : I = j := (div_left_inj' hf.ne').mp h₁
  subst j
  rcases hi.1.eq_or_lt with h|h
  · rw [← h]; simp [polar]
  obtain ⟨m,hm⟩ := h₂ (div_pos h hf)
  rw [sub_eq_iff_eq_add.mp hm,add_comm,← zsmul_eq_mul]
  exact (CylPath.circle I).zsmul m β

theorem injective (hx : action X ≤ I₀) (hy : action Y ≤ I₀)
    (he : frozen d (1,y,X) = frozen d (1,y,Y)) : X = Y := by
  have hm := polar_unique d (y:=y) (α:=PhaseDisk.angle X) (β:=PhaseDisk.angle Y)
    ⟨PhaseDisk.act X,hx⟩ ⟨PhaseDisk.act Y,hy⟩
  simpa only [PhaseDisk.represent] using hm (by simpa only [PhaseDisk.represent] using he)

end Tangential.CapEmbed
