module
public import Proofs.WaveOps.Operator
public import Proofs.Implicit.Regular

/-! An intrinsic expression for the linear operator, its weak action and its compact part. -/
@[expose] public noncomputable section
namespace Tangential.WaveOps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi WaveBorder

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {U : Wall.System g h u} {X Y : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


def matrix (U : Wall.System g h u) (X : graph g.Ω) : Coord g.Ω →L[ℝ] Coord g.Ω :=
  (h^2 • (unit g.Ω - massOf g.Ω) + (Wall.mult U.w).comp (massOf g.Ω) -
    (scalar g.Ω).smulRight (J g.Ω X)).prod (pair (J g.Ω X))

lemma apply (U : Wall.System g h u) (X : graph g.Ω) (v : Coord g.Ω) :
    matrix U X v = (h^2 • (v.1 - massOf g.Ω v) + Wall.mult U.w (massOf g.Ω v) -
      v.2 • J g.Ω X,⟪J g.Ω X,massOf g.Ω v⟫) := rfl

lemma coincides [CompactSpace (↥(closure g.Ω))] (U : Wall.System g h u) (X : graph g.Ω) :
    matrix U X = border U.dom h (Wall.restrict U.smooth.continuousOn) (J g.Ω X) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [apply,border_apply]
  have he : Wall.mult U.w (massOf g.Ω v) =
      includeC U.dom (Wall.restrict U.smooth.continuousOn * readC U.dom v) := by
    apply Lp.ext
    apply (U.coeff (read_ae U.dom v)).trans
    apply EventuallyEq.symm
    apply (product U.dom _ _).trans
    filter_upwards [ae_restrict_mem U.dom.opened.measurableSet] with p hp
    rw [Pi.mul_apply,Pi.mul_apply,extend_restrict U.smooth.continuousOn (subset_closure hp)]
  rw [he]

lemma action (U : Wall.System g h u) (X : graph g.Ω) (v : Coord g.Ω) :
    Law U (graphOf g.Ω v) ((matrix U X v).1 + v.2 • J g.Ω X) := by
  intro Z
  rw [apply,expanded]
  dsimp only
  rw [sub_add_cancel,inner_add_left,real_inner_smul_left]
  have he := inverse_poisson v.1 Z
  exact congrArg (fun t => h^2*t + ⟪Wall.mult U.w (massOf g.Ω v),J g.Ω Z⟫) he

lemma compact_part (U : Wall.System g h u) (X : graph g.Ω) :
    IsCompactOperator (fun v : Coord g.Ω => h^2 • v - matrix U X v) := by
  let A := h^2 • massOf g.Ω - (Wall.mult U.w).comp (massOf g.Ω) +
    (scalar g.Ω).smulRight (J g.Ω X)
  let B := h^2 • scalar g.Ω - pair (J g.Ω X)
  have hc := mass_compact U.dom
  have hR : IsCompactOperator ((scalar g.Ω).smulRight (J g.Ω X)) :=
    (compact_to_finite (scalar g.Ω)).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight _)
  have ha : IsCompactOperator A := ((hc.smul (h^2)).sub (hc.clm_comp (Wall.mult U.w))).add hR
  have he : (fun v : Coord g.Ω => h^2 • v - matrix U X v) = ⇑(A.prod B) := by
    funext v
    apply Prod.ext
    · change h^2 • v.1 - (h^2 • (v.1 - massOf g.Ω v) + Wall.mult U.w (massOf g.Ω v) -
        v.2 • J g.Ω X) = h^2 • massOf g.Ω v - Wall.mult U.w (massOf g.Ω v) + v.2 • J g.Ω X
      rw [smul_sub]; abel
    rfl
  rw [he]
  exact compact_pair ha (compact_to_finite B)

end Tangential.WaveOps
