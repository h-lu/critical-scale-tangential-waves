module
public import Proofs.CylPatch.Smooth

/-! Graph solutions with smooth periodic mass terms and loads have smooth periodic representatives. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

variable {a : Coeff T} (hχ : Strip T R χ) (hζ : Strip T S ζ)
  {ν : SupField}

structure Solves (a : Coeff T) (b : Frame c T) (ν : SupField) (v : Field) (x : H T) : Prop where
  coefficient : Smooth T ν
  source : Smooth T v
  eq : ⇑(a.operator b x - Wall.mult ν (b.R x)) =ᵐ[μ T] v

variable (h : Solves a b ν v x)
include h

lemma Solves.shifted :
    (fun t => CylStrip.move hχ t (a.operator b x - Wall.mult ν (b.R x))) = read hχ h.source := by
  funext t
  exact move_eq b hχ t h.eq h.source.per h.source.reg.continuous
    (read_ae hχ h.source t)

lemma Solves.load (hx : CylStrip.Regular b n x) :
    ContDiff ℝ (↑(n+1:ℕ)) (fun t => CylStrip.move hχ t (a.operator b x)) := by
  obtain ⟨S,ζ,hζ,hp⟩ := pad hχ.pos R
  have he : (fun t => CylStrip.move hχ t (a.operator b x)) =
      fun t => read hχ h.source t + mulAt hζ h.coefficient t (low b hχ t x) := by
    funext t
    simp only [← h.shifted hχ,map_sub,move_mult b hχ hζ hp h.coefficient,mulAt,low,
      ContinuousLinearMap.comp_apply,sub_add_cancel]
  rw [he]
  exact ((read_smooth _ _).of_le (by simp)).add
    ((smooth_mul hζ h.coefficient).clm_apply (hx.value hχ))

lemma Solves.regular (n : ℕ) : CylStrip.Regular b n x := by
  induction n with
  | zero => exact regular_zero b x
  | succ n ih => exact gain a ih (fun _ _ hχ => h.load hχ ih)

lemma Solves.graph : ContDiff ℝ ∞ (fun t => graph b hχ t x) := by
  rw [contDiff_infty]
  intro n
  exact (smooth_graph hχ a (h.regular n) (h.load hχ (h.regular n))).of_le (by simp)

theorem Solves.smooth : Smooth T (b.B x) := by
  obtain ⟨S,ζ,hζ,hp⟩ := pad b.pos 1
  have he : (b.B x : Field) = fun t => ev 0 (b.B (CylPatch.graph b hζ t x)) := by
    funext t
    change _ = b.B (CylPatch.graph b hζ t x) 0
    rw [value,hp.value (by simp),one_mul,zero_add]
  refine ⟨?_,b.period x⟩
  rw [he]
  exact (ev 0).contDiff.comp (b.B.contDiff.comp (h.graph hζ))

omit h in
theorem eigen_smooth (a : Coeff T) (b : Frame c T) (hν : Smooth T (ν:Field))
    (he : a.operator b x = Wall.mult ν (b.R x)) : Smooth T (b.B x) := by
  apply Solves.smooth (a:=a) (ν:=ν) (v:=0)
  refine ⟨hν,⟨contDiff_const,rfl⟩,?_⟩
  rw [he,sub_self]
  exact Lp.coeFn_zero ..

end Tangential.CylPatch
