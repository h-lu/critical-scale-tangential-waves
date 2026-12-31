module
public import Proofs.Floquet.Derivative
public import TauCeti.Analysis.InnerProductSpace.Complexification

/-! Complexification of the real mass and graph coordinates using
Tau Ceti's L² complexification. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Galerkin TauCeti WithLp Filter Set
open scoped InnerProductSpace Topology

abbrev CSp (X : Type*) := WithLp 2 (Complexification X)
abbrev Space (T : ℝ) := CSp (H T)

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def reP (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : CSp X →L[ℝ] X :=
  (fstL 2 ℝ X X).comp (complexificationEquivProd X).toContinuousLinearEquiv.toContinuousLinearMap

def imP (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : CSp X →L[ℝ] X :=
  (sndL 2 ℝ X X).comp (complexificationEquivProd X).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma reP_apply (x : CSp X) : reP X x = x.ofLp.re := by simp [reP]
@[simp] lemma imP_apply (x : CSp X) : imP X x = x.ofLp.im := by simp [imP]

section
variable {Y : Type*}
def mk (x y : Y) : CSp Y := toLp 2 ⟨x,y⟩
@[simp] lemma mk_re (x y : Y) : (mk x y).ofLp.re = x := rfl
@[simp] lemma mk_im (x y : Y) : (mk x y).ofLp.im = y := rfl
lemma mk_self (z : CSp Y) : mk z.ofLp.re z.ofLp.im = z := rfl

lemma ext {z w : CSp Y} (h : z.ofLp.re = w.ofLp.re) (k : z.ofLp.im = w.ofLp.im) : z = w :=
  ofLp_injective 2 (Complexification.ext h k)

end

lemma decomp (x : CSp X) :
    complexificationOfRealₗᵢ X x.ofLp.re +
      Complex.I • complexificationOfRealₗᵢ X x.ofLp.im = x := by
  apply ofLp_injective 2
  simp only [ofLp_add,ofLp_smul,complexificationOfRealₗᵢ_apply]
  exact Complexification.re_add_I_smul_im _

lemma mk_eq (x y : X) : mk x y = complexificationOfRealₗᵢ X x +
    Complex.I • complexificationOfRealₗᵢ X y := (decomp _).symm

lemma mk_tendsto {α : Type*} {l : Filter α} {f g : α → X} {x y : X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => mk (f i) (g i)) l (𝓝 (mk x y)) := by
  simp_rw [mk_eq]
  have h := (complexificationOfRealₗᵢ X).continuous
  exact (h.continuousAt.tendsto.comp hf).add ((h.continuousAt.tendsto.comp hg).const_smul _)

lemma compact_complexify {A : X →L[ℝ] X} (h : IsCompactOperator A) :
    IsCompactOperator A.complexifyL2 := by
  let j := (complexificationOfRealₗᵢ X).toContinuousLinearMap
  have he : ⇑A.complexifyL2 = (j ∘ A ∘ reP X) + Complex.I • (j ∘ A ∘ imP X) :=
    funext fun x => by simpa [j] using (decomp (A.complexifyL2 x)).symm
  rw [he]
  exact ((h.comp_clm (reP X)).clm_comp j).add
    (((h.comp_clm (imP X)).clm_comp j).smul Complex.I)

lemma symmetric {A B : X →L[ℝ] X} (h : ∀ x y, ⟪A x,B y⟫_ℝ = ⟪B x,A y⟫_ℝ)
    (x y : CSp X) :
    ⟪A.complexifyL2 x,B.complexifyL2 y⟫_ℂ = ⟪B.complexifyL2 x,A.complexifyL2 y⟫_ℂ := by
  apply Complex.ext <;> simp [h]

lemma skew {A B : X →L[ℝ] X} (h : ∀ x y, ⟪A x,B y⟫_ℝ = -⟪B x,A y⟫_ℝ)
    (x y : CSp X) :
    ⟪A.complexifyL2 x,B.complexifyL2 y⟫_ℂ = -⟪B.complexifyL2 x,A.complexifyL2 y⟫_ℂ := by
  apply Complex.ext <;> simp [h] <;> ring

lemma complexify_injective {A : X →L[ℝ] X} (h : Function.Injective A) :
    Function.Injective A.complexifyL2 := fun _ _ e =>
  ext (h (by simpa using congrArg (fun z : CSp X => z.ofLp.re) e))
    (h (by simpa using congrArg (fun z : CSp X => z.ofLp.im) e))
end

end Tangential.Floquet
