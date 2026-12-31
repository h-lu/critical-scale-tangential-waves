module
public import Proofs.PhaseModel.Main

/-! Graph representatives of the first and second angular derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

include h hu

lemma axis_point (hp : p ∈ U) :
    (b.B (null b p.2.2) : Field) =
      c.kStar • stretch c.kStar (wave (theta (primary b)) p) := by
  rw [null,axis_value b (disk_core b h (hu.small p hp)),primary_field b h hu hp,
    dy_stretch,wave_y hu.stable (primary_family b h hu) hp]

lemma null_load (hp : p ∈ U) :
    b.R (null b p.2.2) = c.kStar • load c (theta (primary b)) p := by
  refine Lp.ext ((b.R_ae _).trans ?_)
  rw [axis_point b h hu hp]
  exact ((Lp.coeFn_smul ..).trans
    ((load_ae b hu.stable (angular_family (primary_family b h hu)) hp).const_smul _)).symm

lemma angular_load (hp : p ∈ U) :
    b.angularOp (disk b p.2.2) =
      (-(c.kStar^2)) • load c (theta (theta (primary b))) p := by
  have hx := disk_core b h (hu.small p hp)
  have he := b.angularOp_input ⟨_,hx⟩
  rw [b.represented hx] at he
  rw [he]
  change D.embed _ = _ • D.embed (PhaseOrbit.core c _ _)
  rw [← map_smul]
  apply congrArg D.embed
  apply Subtype.ext
  change K (b.B (disk b p.2.2)) = (-(c.kStar^2)) • (PhaseOrbit.core c _ p).val
  have hf := primary_family b h hu
  rw [K,primary_field b h hu hp,ddy_stretch,wave_y hu.stable hf hp,
    wave_y hu.stable (angular_family hf) hp,neg_smul,
    core_read b hu.stable (angular_family (angular_family hf)) hp]

lemma forcing_load (hp : p ∈ U) :
    forcing b p.2.2 = (-2*frequency c p) • load c (theta (theta (primary b))) p := by
  rw [forcing,angular_load b h hu hp,smul_smul]
  congr 1
  rw [frequency]
  have := b.lines.kStar_pos
  field_simp

lemma orthogonal (hv : Family U v) (hp : p ∈ U)
    (he : mean v (theta (primary b)) p = 0) :
    ⟪load c v p,b.R (null b p.2.2)⟫ = 0 := by
  rw [mean_load hu.stable hv (angular_family (primary_family b h hu)) b hp] at he
  rw [null_load b h hu hp,real_inner_smul_right,
    (div_eq_zero_iff.mp he).resolve_right b.pos.ne',mul_zero]

end Tangential.PhaseModel
