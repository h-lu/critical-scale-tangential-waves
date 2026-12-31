module
public import Proofs.WaveParam.Coefficients

/-! Phase regularity of the full bordered operator on the fixed space. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

open Wall
open scoped RealInnerProductSpace

lemma diffusion_jets (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets false (fun p _ => p.1^2) := by
  refine Regime.const_jet (run d P) (v:=fun p => p.1^2)
    (Regime.Rate.poly_iff.mpr ⟨2,1,one_pos,?_⟩)
  exact Eventually.of_forall fun z t => by
    rw [one_mul,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),scale]

lemma linear_jets (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets false (fun p t => linear d p.1 p.2 t) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let D := Wall.domain d.geo
  have hd := (phase_jets d hP).map (includeC D)
  have h₀ := (diffusion_jets d P).pair (ContinuousLinearMap.lsmul ℝ ℝ)
    ((run d P).constant (unit g.Ω - massOf g.Ω))
  have h₁ := (potential_jets d P).map (WaveOps.prod D)
  have h₂ := hd.map (ContinuousLinearMap.smulRightL ℝ (Coord g.Ω) (H g.Ω) (scalar g.Ω))
  have hu := ((run d P).constant (inject g.Ω)).comp ((h₀.add h₁).sub h₂)
  have hn := (hd.map (innerSL ℝ (E:=H g.Ω))).comp ((run d P).constant (massOf g.Ω))
  have hv := ((run d P).constant (ContinuousLinearMap.inr ℝ (H g.Ω) ℝ)).comp hn
  apply (hu.add hv).congr
  refine Eventually.of_forall fun p t => ContinuousLinearMap.ext fun v => ?_
  change (p.1^2 • (v.1 - massOf g.Ω v) +
    includeC D (pack g (potential d p.1 p.2 t) * readC D v) - v.2 • direction d p.1 p.2 t,0) +
    (0,⟪direction d p.1 p.2 t,massOf g.Ω v⟫) = _
  simp only [Prod.mk_add_mk,add_zero,zero_add]
  rfl

lemma rhs_jets (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets true (fun p t => rhs d p.1 p.2 t) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  exact (((defect_jets d P).map (includeC (Wall.domain d.geo))).map (inject g.Ω)).neg

lemma inverse_rate (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Rate false (fun p t => (linear d p.1 p.2 t).inverse) := by
  refine Regime.Rate.poly_iff.mpr ⟨-(power P)*4,16,by norm_num,along.mpr ?_⟩
  filter_upwards [WaveOps.uniform d hP] with h hu I n z hi t
  change ‖(linear d h I t).inverse‖ ≤ 16*h^(-(power P)*4)
  have he : h^(-(power P)*4) = (size P h)^4 := by
    rw [Real.rpow_mul z.pos.le,Real.rpow_neg z.pos.le]
    norm_cast
  rw [he]
  exact (hu I n z hi t).2

end Tangential.WaveParam
