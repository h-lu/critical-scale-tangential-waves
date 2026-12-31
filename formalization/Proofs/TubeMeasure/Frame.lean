module
public import Proofs.SectionCut.Sections
public import Proofs.Levels.Spectrum
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Basis.Fin

/-! Tangent and normal derivatives along the given unit-speed covering, in either orientation. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

variable {g : Geometry}

lemma perpendicular {v : ℝ → Pt} (hv : ContDiff ℝ ∞ v) (hm : ∀ t, mag (v t) = 1) (y : ℝ) :
    dot2 (deriv v y) (v y) = 0 := by
  have hd := (hv.differentiable (by simp) y).hasDerivAt
  have hu := (hasFDerivAt_fst (𝕜:=ℝ) (p:=v y)).comp_hasDerivAt y hd
  have hw := (hasFDerivAt_snd (𝕜:=ℝ) (p:=v y)).comp_hasDerivAt y hd
  have he := ((hu.fun_pow 2).add (hw.fun_pow 2)).deriv
  have hh : (fun t => (v t).1^2+(v t).2^2) = fun _ => (1:ℝ) := by
    funext t
    rw [← mag_sq,hm,one_pow]
  change deriv (fun t => (v t).1^2+(v t).2^2) y = _ at he
  rw [hh,deriv_const] at he
  simp at he
  unfold dot2
  linarith only [he]

lemma normal_slope (hg : g.Admissible) (y : ℝ) :
    deriv g.normal y = g.curvature y • deriv g.γ y := by
  have ht := hg.frame.decomposition y (deriv g.normal y)
  rw [perpendicular hg.frame.normal_smooth hg.frame.n_unit,zero_smul,add_zero,dot_symm] at ht
  exact ht.symm

lemma tangent_slope (hg : g.Admissible) (y : ℝ) :
    deriv (deriv g.γ) y = -g.curvature y • g.normal y := by
  have hs := (contDiff_infty_iff_deriv.mp hg.smooth).2
  have h₁ := (hg.frame.normal_smooth.differentiable (by simp) y).hasDerivAt
  have h₂ := (hs.differentiable (by simp) y).hasDerivAt
  have hd {f : ℝ → Pt} {u : Pt} (h : HasDerivAt f u y) :
      HasDerivAt (fun t => (f t).1) u.1 y ∧ HasDerivAt (fun t => (f t).2) u.2 y :=
    ⟨(hasFDerivAt_fst (𝕜:=ℝ) (p:=f y)).comp_hasDerivAt y h,
      (hasFDerivAt_snd (𝕜:=ℝ) (p:=f y)).comp_hasDerivAt y h⟩
  have he := (((hd h₁).1.mul (hd h₂).1).add ((hd h₁).2.mul (hd h₂).2)).deriv
  have hz : (fun t => dot2 (g.normal t) (deriv g.γ t)) = fun _ => 0 := funext hg.frame.orthogonal
  change deriv (fun t => dot2 (g.normal t) (deriv g.γ t)) y = _ at he
  rw [hz,deriv_const] at he
  have ht := hg.frame.decomposition y (deriv (deriv g.γ) y)
  have he' : dot2 (deriv (deriv g.γ) y) (g.normal y) = -g.curvature y := by
    unfold Geometry.curvature dot2
    linarith only [he]
  rw [perpendicular hs hg.unit,zero_smul,zero_add,he'] at ht
  exact ht.symm

end Tangential.TubeMeasure
