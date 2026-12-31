module
public import Proofs.Long.Stationary

/-! Classical graph estimates for a trial and its error in physical
coordinates. No higher smoothness at a join is required. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter MeasureTheory
open scoped Topology RealInnerProductSpace
variable {c : Cells} {V : Line} {T : ℝ} {f g : Field}

lemma Galerkin.Frame.interpolation (b : Frame c T) (x : H T) (p : Pt) :
    |b.B x p|^2 ≤ (2*T⁻¹+4)*‖b.R x‖*‖x‖ := by
  refine b.input_dense.induction_on
    (p:=fun y => |b.B y p|^2 ≤ (2*T⁻¹+4)*‖b.R y‖*‖y‖) x
    (isClosed_le ((b.at_point _).abs.pow 2) (by fun_prop)) ?_
  intro y
  rw [b.R_input,D.norm,b.input_norm,b.B_input]
  exact (y.good.regular b.pos b.lines.isUpper).uniform b.lines p

lemma Galerkin.Frame.coercivity (b : Frame c T) (x : H T) :
    ‖b.R x‖^2 ≤ ⟪b.R x,x⟫ := by
  refine b.input_dense.induction_on (p:=fun y => ‖b.R y‖^2 ≤ ⟪b.R y,y⟫) x
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [b.R_input,D.norm,pair_of_ae (D.ae _) (b.input_ae _),
    ← (y.good.strong b.pos b.lines.isUpper).value]
  exact mass_E b.lines (y.good.form b.pos)

namespace PeriodLaw

structure Domain (V : Line) (T : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  period : Period f T
  mass : L2Cell (some T) f
  image : L2Cell (some T) (A V f)
  normal : Data.Even f
  axial : EvenZ f

namespace Domain
variable (h : Domain V T f)
include h

lemma add (k : Domain V T g) : Domain V T (f+g) := by
  refine ⟨h.smooth.add k.smooth,congrArg₂ (· + ·) h.period k.period,
    h.mass.add k.mass,?_,fun s z => ?_,fun s z => ?_⟩
  · rw [A_add V h.smooth k.smooth]
    exact h.image.add k.image
  · rw [Pi.add_apply,Pi.add_apply,h.normal,k.normal]
  rw [Pi.add_apply,Pi.add_apply,h.axial,k.axial]

lemma smul (a : ℝ) : Domain V T (a • f) := by
  refine ⟨h.smooth.const_smul a,congrArg (a • ·) h.period,h.mass.const_smul a,?_,
    fun s z => ?_,fun s z => ?_⟩
  · rw [A_smul]
    exact h.image.const_smul _
  · rw [Pi.smul_apply,Pi.smul_apply,h.normal]
  rw [Pi.smul_apply,Pi.smul_apply,h.axial]

lemma sub (k : Domain V T g) : Domain V T (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma norm_pos (ht : 0 < T) (hf : f ≠ 0) : 0 < N T f :=
  (massNorm_nonneg ..).lt_of_ne fun e => hf (Allowed.eq_zero
    (show Allowed (some T) f from ⟨ht,h.period⟩) h.smooth.continuous (massNorm_zero h.mass e.symm))

end Domain

namespace Domain
variable (h : Domain c.upper T f) (hc : c.Lines) (ht : 0 < T)
include h

lemma representation (b : Frame c T) :
    ∃ x : H T, (b.B x : Field) = f ∧
      (x : Field) =ᵐ[volume.restrict (region (some T))] A c.upper f ∧
      (b.R x : Field) =ᵐ[volume.restrict (region (some T))] f := by
  let x := h.image.toLp _
  have he := b.B_of_image h.smooth h.period h.mass h.image.coeFn_toLp
  exact ⟨x,he,h.image.coeFn_toLp,(b.R_ae x).trans (EventuallyEq.of_eq he)⟩

include hc ht
lemma uniform (p : Pt) :
    |f p|^2 ≤ (2*T⁻¹+4)*N T f*N T (A c.upper f) := by
  obtain ⟨b⟩ := frame hc ht
  obtain ⟨x,he,ha,hf⟩ := h.representation b
  unfold N
  rw [massNorm_of_ae ha,massNorm_of_ae hf,← he]
  exact b.interpolation _ _

lemma energy : N T f ^ 2 ≤ pair (some T) f (A c.upper f) := by
  obtain ⟨b⟩ := frame hc ht
  obtain ⟨x,_,ha,hf⟩ := h.representation b
  unfold N
  rw [massNorm_of_ae hf,← pair_of_ae hf ha]
  exact b.coercivity _

lemma green (k : Domain c.upper T g) :
    pair (some T) f (A c.upper g) = pair (some T) (A c.upper f) g := by
  obtain ⟨b⟩ := frame hc ht
  obtain ⟨x,_,ha,hf⟩ := h.representation b
  obtain ⟨y,_,hb,hg⟩ := k.representation b
  rw [← pair_of_ae hf hb,← pair_of_ae ha hg,b.R_green]

end Domain
end PeriodLaw
end Tangential
