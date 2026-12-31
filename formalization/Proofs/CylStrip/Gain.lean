module
public import Proofs.CylStrip.Limit

/-! Translation of the function and its first spatial derivatives gains one order over the graph variables. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

lemma comp_move (b : Frame c T) (hχ : Strip T R χ) (i : Fin 7) (u : D T) (t : Pt) :
    move hχ t (b.component i (b.input u)) =
      read hχ (smooth_core (D.entry i u).good) t := by
  rw [b.component_input,move_embed b]

lemma value_deriv (b : Frame c T) (hχ : Strip T R χ) (x : H T) (t : Pt) :
    HasFDerivAt (fun q => move hχ q (b.R x))
      (row (move hχ t (b.component 1 x)) (move hχ t (b.component 2 x))) t := by
  apply extend_deriv b hχ b.R (b.component 1) (b.component 2) _ x t
  intro u p
  simp_rw [b.R_input,move_embed b,comp_move b]
  exact read_deriv hχ (smooth_core u.good) p

lemma first_deriv (b : Frame c T) (hχ : Strip T R χ) (x : H T) (t : Pt) :
    HasFDerivAt (fun q => move hχ q (b.component 1 x))
      (row (move hχ t (b.component 3 x)) (move hχ t (b.component 4 x))) t := by
  apply extend_deriv b hχ (b.component 1) (b.component 3) (b.component 4) _ x t
  intro u p
  have he : D.entry 4 u = D.Y (D.X u) :=
    Subtype.ext (commute (c2 u.good.smooth))
  simp_rw [comp_move b,he]
  exact read_deriv hχ (smooth_core u.good.first) p

lemma second_deriv (b : Frame c T) (hχ : Strip T R χ) (x : H T) (t : Pt) :
    HasFDerivAt (fun q => move hχ q (b.component 2 x))
      (row (move hχ t (b.component 4 x)) (move hχ t (b.component 5 x))) t := by
  apply extend_deriv b hχ (b.component 2) (b.component 4) (b.component 5) _ x t
  intro u p
  simp_rw [comp_move b]
  exact read_deriv hχ (smooth_core u.good.second) p

def Regular (b : Frame c T) (n : ℕ) (x : H T) :=
  ∀ ⦃R χ⦄ (hχ : Strip T R χ) (i : Fin 7), i ≠ 6 → ContDiff ℝ n (fun t => move hχ t (b.component i x))

lemma regular_zero (b : Frame c T) (x : H T) : Regular b 0 x := by
  intro R χ hχ i _
  simpa using cont_move b hχ (b.component i x)

lemma Regular.gain (hx : Regular b n x) (hχ : Strip T R χ) (i j : Fin 7) (hi : i ≠ 6) (hj : j ≠ 6)
    (z : H T)
    (h : ∀ t, HasFDerivAt (fun q => move hχ q z)
      (row (move hχ t (b.component i x)) (move hχ t (b.component j x))) t) :
    ContDiff ℝ (↑(n+1 : ℕ)) (fun t => move hχ t z) := by
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine ⟨fun t => (h t).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (fun t => move hχ t z) = fun t =>
    row (move hχ t (b.component i x)) (move hχ t (b.component j x)) from
      funext fun t => (h t).fderiv]
  exact row_smooth (hx hχ i hi) (hx hχ j hj)

lemma Regular.value (hx : Regular b n x) (hχ : Strip T R χ) :
    ContDiff ℝ (↑(n+1 : ℕ)) (fun t => move hχ t (b.R x)) :=
  hx.gain hχ 1 2 (by decide) (by decide) _ (value_deriv b hχ x)

lemma Regular.first (hx : Regular b n x) (hχ : Strip T R χ) :
    ContDiff ℝ (↑(n+1 : ℕ)) (fun t => move hχ t (b.component 1 x)) :=
  hx.gain hχ 3 4 (by decide) (by decide) _ (first_deriv b hχ x)

lemma Regular.second (hx : Regular b n x) (hχ : Strip T R χ) :
    ContDiff ℝ (↑(n+1 : ℕ)) (fun t => move hχ t (b.component 2 x)) :=
  hx.gain hχ 4 5 (by decide) (by decide) _ (second_deriv b hχ x)

end Tangential.CylStrip
