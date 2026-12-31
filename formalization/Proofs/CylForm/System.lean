module
public import Proofs.CylPatch.Classical
public import Waves.CurveSpectrum

/-! The exact mass, form and differential equation on a stretched periodic cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

def mass (T : ℝ) (M : Field) (v : Jet) :=
  ∫ p in slab T, M p * v.1 p ^ 2

def form (T : ℝ) (M V : Field) (v : Jet) :=
  ∫ p in slab T, M p * (v.2.1 p ^ 2 + v.2.2 p ^ 2 / M p ^ 2 + V p * v.1 p ^ 2)

def mode (T : ℝ) (M V : Field) (l : ℝ) (v : Field) :=
  v ≠ 0 ∧ Period v T ∧ ContDiff ℝ 2 v ∧ MemLp v 2 (volume.restrict (slab T)) ∧
    ∀ p, -dx (M * dx v) p / M p - dy (dy v / M) p / M p + V p * v p = l * v p

structure System (c : Cells) (T : ℝ) (M V : Field) where
  frame : Frame c T
  coeff : CylPatch.Coeff T
  offset : ℝ
  pos : ∀ p, 0 < M p
  normal : ∀ p, 1 + coeff.d p = M p
  tangent : ∀ p, 1 + coeff.e p = (M p)⁻¹
  first : (coeff.j:Field) = dx M
  second : (coeff.k:Field) = dy M⁻¹
  potential : ∀ p, 2 * c.upper p.1 + coeff.m p * c.upper p.1 = M p * (V p + offset)
  positive : ∀ p, 1 ≤ M p * (V p + offset)
  unit : IsUnit (coeff.operator frame)

namespace System
variable (d : System c T M V)

def den := (1:SupField) + d.coeff.d
def rev := (1:SupField) + d.coeff.e
def Z (p : Pt) := M p * (V p + d.offset)
def L (f : Field) := -dx (M * dx f) - dy (M⁻¹ * dy f) + d.Z * f

lemma den_eq : (d.den:Field) = M := funext d.normal
lemma rev_eq : (d.rev:Field) = M⁻¹ := funext d.tangent

include d in
lemma smooth : Smooth T M := by
  rw [← d.den_eq]
  exact CylPatch.Smooth_add (f:=1) ⟨contDiff_const,rfl⟩ d.coeff.hd

include d in
lemma smooth_inv : Smooth T M⁻¹ := by
  rw [← d.rev_eq]
  exact CylPatch.Smooth_add (f:=1) ⟨contDiff_const,rfl⟩ d.coeff.he

lemma smooth_Z : Smooth T d.Z := by
  have hu := CylPatch.upper d.frame.lines T
  have hs : Smooth T (fun _ => (2:ℝ)) := ⟨contDiff_const,rfl⟩
  have he : d.Z = (fun _ => (2:ℝ)) * liftLine c.upper +
      (d.coeff.m:Field)*liftLine c.upper := funext fun p => (d.potential p).symm
  rw [he]
  exact CylPatch.Smooth_add (hs.mul hu) (d.coeff.hm.mul hu)

lemma expression (hf : ContDiff ℝ 2 f) :
    CylBase.expression c d.coeff.d d.coeff.e d.coeff.j d.coeff.k d.coeff.m f = d.L f := by
  funext p
  rw [CylBase.expression,L,dx_mul d.smooth.diff (diff_dx hf),
    dy_mul d.smooth_inv.diff (diff_dy hf),d.first,d.second]
  simp only [A,lap,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul,liftLine,Z,Pi.inv_apply]
  linear_combination -dx (dx f) p * d.normal p - dy (dy f) p * d.tangent p + f p * d.potential p

lemma point (f : Field) (p : Pt) :
    -dx (M * dx f) p / M p - dy (dy f / M) p / M p + V p * f p = l * f p ↔
    d.L f p = (l + d.offset) * M p * f p := by
  rw [div_eq_mul_inv (dy f),mul_comm (dy f),L]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Z]
  have hh := (d.pos p).ne'
  field_simp
  constructor <;> intro h <;> linear_combination h

end System

end Tangential.CylForm
