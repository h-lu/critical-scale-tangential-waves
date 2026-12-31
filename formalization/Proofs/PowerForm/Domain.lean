module
public import Proofs.PowerSpace.Invariant

/-! Smooth frozen test functions with rapid normal decay and compact tangential support. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

def domain : Submodule ℝ Field where
  carrier := {f | Good f ∧ CompactZ f}
  zero_mem' := ⟨good_of_rapid (compact_rapid contDiff_const HasCompactSupport.zero),of_compact HasCompactSupport.zero⟩
  add_mem' := fun {_ _} h j => ⟨h.1.add j.1,h.2.add j.2⟩
  smul_mem' := by
    intro a f h
    have he : a • f = transverse (fun _ => a) * f := rfl
    rw [he]
    exact ⟨Transverse.mult_good h.1 contDiff_const,h.2.left _⟩

abbrev D := ↥domain

def compact (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : D :=
  ⟨f,good_of_rapid (compact_rapid hf hs),of_compact hs⟩

def pure (hr : Good R) (hp : compactLine p) : D :=
  ⟨transverse p * R,Transverse.mult_good hr hp.1,compactZ hp R⟩

lemma good (u : D) : Good (u : Field) := u.property.1
lemma bounded (u : D) : CompactZ (u : Field) := u.property.2
lemma smooth (u : D) : ContDiff ℝ ∞ (u : Field) := (good u).smooth
lemma l2 (u : D) : MemLp (u : Field) 2 := ((good u).test (bounded u)).l2

def jetMap : D →ₗ[ℝ] Jet where
  toFun := fun u => jet u
  map_add' := fun u v => jet_add (good u).diff (good v).diff
  map_smul' := fun t u => jet_smul t u

def xMap : D →ₗ[ℝ] D where
  toFun u := ⟨dx u,(good u).x,(bounded u).x⟩
  map_add' := fun u v => Subtype.ext (dx_add (good u).diff (good v).diff)
  map_smul' := fun t u => Subtype.ext (by change dx (t • (u : Field)) = _; simp)

def yMap : D →ₗ[ℝ] D where
  toFun u := ⟨dy u,(good u).y,(bounded u).y⟩
  map_add' := fun u v => Subtype.ext (dy_add (good u).diff (good v).diff)
  map_smul' := fun t u => Subtype.ext (by change dy (t • (u : Field)) = _; simp)

def multiply (hV : Moderate V) : D →ₗ[ℝ] D where
  toFun u := ⟨V * (u : Field),(good u).mul_left hV,(bounded u).left _⟩
  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
  map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _)

def scalar (R : Field) : Submodule ℝ D where
  carrier := {u | ∃ p, compactLine p ∧ (u : Field) = transverse p * R}
  zero_mem' := ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,by ext; simp [transverse]⟩
  add_mem' := by
    rintro u v ⟨p,hp,hu⟩ ⟨q,hq,hv⟩
    refine ⟨p+q,⟨hp.1.add hq.1,hp.2.add hq.2⟩,?_⟩
    rw [Submodule.coe_add,hu,hv,← add_mul]
    rfl
  smul_mem' := by
    rintro s u ⟨p,hp,hu⟩
    refine ⟨s • p,⟨hp.1.const_smul s,hp.2.smul_left (f:=fun _ => s)⟩,?_⟩
    rw [Submodule.coe_smul_of_tower,hu,← smul_mul_assoc]
    rfl

lemma scalar_pure (hr : Good R) (hp : compactLine p) : pure hr hp ∈ scalar R :=
  ⟨p,hp,rfl⟩

end Tangential.PowerForm
