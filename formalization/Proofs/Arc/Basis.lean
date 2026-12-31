module
public import Proofs.Arc.Frame

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry}

def basis (g : Geometry) (t : ℝ) : Pt →L[ℝ] Pt :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g.γ t) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g.normal t)

lemma basis_eq (t : ℝ) (x : Pt) :
    basis g t x = x.1 • deriv g.γ t + x.2 • g.normal t := rfl

def coords (g : Geometry) (t : ℝ) (v : Pt) :=
  (dot2 v (deriv g.γ t),dot2 v (g.normal t))

lemma dot_add (x y z : Pt) : dot2 (x+y) z = dot2 x z + dot2 y z := by
  simp only [dot2,Prod.fst_add,Prod.snd_add]
  ring

namespace Frame
variable (b : Frame g)
include b

lemma left (t : ℝ) : Function.LeftInverse (coords g t) (basis g t) := by
  intro x
  have ht : dot2 (deriv g.γ t) (g.normal t) = 0 := by rw [dot_symm,b.orthogonal]
  simp [coords,basis_eq,dot_add,dot_left,mag_dot,b.unit,b.n_unit,b.orthogonal,ht]

lemma onto (t : ℝ) : Function.Surjective (basis g t) :=
  (LinearMap.injective_iff_surjective (f:=(basis g t).toLinearMap)).mp (b.left t).injective

lemma decomposition (t : ℝ) (v : Pt) :
    dot2 v (deriv g.γ t) • deriv g.γ t + dot2 v (g.normal t) • g.normal t = v :=
  (b.left t).rightInverse_of_surjective (b.onto t) v

def equiv (t : ℝ) : Pt ≃L[ℝ] Pt :=
  ContinuousLinearEquiv.ofBijective (basis g t)
    (LinearMap.ker_eq_bot.mpr (b.left t).injective) (LinearMap.range_eq_top.mpr (b.onto t))

lemma deriv_tube (t : ℝ) : HasFDerivAt (fun p : Pt => g.tube p.1 p.2) (basis g t) (t,0) := by
  have hf := hasFDerivAt_fst (𝕜:=ℝ) (p:=(t,(0:ℝ)))
  have hs := hasFDerivAt_snd (𝕜:=ℝ) (p:=(t,(0:ℝ)))
  have he := ((b.smooth.differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp
    (t,(0:ℝ)) hf).add (hs.smul
    ((b.normal_smooth.differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp
      (t,(0:ℝ)) hf))
  simp only [Function.comp_apply,zero_smul,zero_add] at he
  exact he

lemma local_inj (t : ℝ) :
    ∃ V ∈ 𝓝 ((t,0):Pt), InjOn (fun p : Pt => g.tube p.1 p.2) V := by
  have hd : HasStrictFDerivAt (fun p : Pt => g.tube p.1 p.2)
      (b.equiv t : Pt →L[ℝ] Pt) (t,0) :=
    b.tube_smooth.contDiffAt.hasStrictFDerivAt (b.deriv_tube t) (by simp)
  let H := hd.toOpenPartialHomeomorph _
  exact ⟨H.source,H.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source,H.injOn⟩

end Frame

end Tangential.Arc
