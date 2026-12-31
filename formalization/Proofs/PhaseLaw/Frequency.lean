module
public import Proofs.PhaseLaw.Regular

/-! Invariant periodic scalars, action averages and their derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

namespace Freq

lemma const (g : Geometry) (c : Cells) (t : ℝ) : Freq g c (fun _ => t) :=
  ⟨PhaseScalar.constant _ _,fun _ => rfl⟩

lemma add (hk : Freq g c k) (hl : Freq g c l) : Freq g c (k+l) :=
  ⟨hk.toBasic.add hl.toBasic,fun p => by simp only [Pi.add_apply,hk.periodic,hl.periodic]⟩

lemma sub (hk : Freq g c k) (hl : Freq g c l) : Freq g c (k-l) :=
  ⟨hk.toBasic.sub hl.toBasic,fun p => by simp only [Pi.sub_apply,hk.periodic,hl.periodic]⟩

lemma smul (hk : Freq g c k) (t : ℝ) : Freq g c (t • k) :=
  ⟨(PhaseScalar.constant _ t).mul hk.toBasic,fun p => by simp only [Pi.smul_apply,hk.periodic]⟩

lemma zero (g : Geometry) (c : Cells) : Freq g c 0 := const g c 0

lemma act (g : Geometry) (c : Cells) : Freq g c PhaseScalar.level :=
  ⟨basic_level _,fun _ => rfl⟩

lemma mean (hu : Regular g c u) (hv : Regular g c v) : Freq g c (mean u v) := by
  refine ⟨basic_mean (stable g c) hu.family hv.family,fun p => ?_⟩
  have he (w : Data) (hw : Regular g c w) : wave w (translated g p) = wave w p := by
    funext z
    exact congrFun (hw.periodic (sweep p z.2)) _
  rw [PhaseOrbit.mean,PhaseOrbit.mean,he u hu,he v hv]

lemma angular (hk : Freq g c k) (hp : p ∈ band g c) : fderiv ℝ k p (vector p) = 0 := by
  have hd := sweep_deriv p 0
  rw [sweep_zero] at hd
  have hd' := ((hk.smooth p hp).differentiableAt (by simp)).hasFDerivAt
  have he : k ∘ sweep p = fun _ => k p := funext (hk.inv _ hp)
  have hx := HasFDerivAt.comp_hasDerivAt (l:=k) (l':=fderiv ℝ k p) (f:=sweep p) 0 (by
    rw [sweep_zero]; exact hd') hd
  rw [he] at hx
  exact hx.unique (hasDerivAt_const _ _)

end Freq

end Tangential.PhaseScale
