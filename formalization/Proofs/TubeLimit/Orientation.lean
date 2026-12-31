module
public import Proofs.TubeLimit.Tangent
public import Proofs.Data.Reverse

/-! Both arclength orientations of the tangent map preserve the normalized matched equation. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry

variable {g : Geometry} {y : ℝ} {u : Field}

lemma orthogonal_sign {n d : Pt} (hn : mag n = 1) (hd : mag d = 1) (he : dot2 n d = 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ d.1 = -n.2*e ∧ d.2 = n.1*e := by
  let e := n.1*d.2-n.2*d.1
  have h₁ : n.1^2+n.2^2 = 1 := (mag_sq n).symm.trans (by rw [hn,one_pow])
  have h₂ : d.1^2+d.2^2 = 1 := (mag_sq d).symm.trans (by rw [hd,one_pow])
  have h₃ : e^2 = 1 := by
    rw [show e^2 = (n.1^2+n.2^2)*(d.1^2+d.2^2) - (dot2 n d)^2 by unfold e dot2; ring,
      h₁,h₂,he]
    norm_num
  refine ⟨e,sq_eq_one_iff.mp h₃,?_,?_⟩ <;> unfold e <;> unfold dot2 at he
  · linear_combination n.1*he - d.1*h₁
  · linear_combination n.2*he - d.2*h₁

lemma oriented (hg : g.Admissible) (y : ℝ) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ p : Pt,
      tangent g y p = mapPoint hg y 0 (p.1,e*p.2) := by
  obtain ⟨e,h,hx,hy⟩ := orthogonal_sign (hg.frame.n_unit y) (hg.unit y)
    (hg.frame.orthogonal y)
  refine ⟨e,h,fun p => ?_⟩
  let z := Blowup.move (-(0:ℝ)/g.κ y,0) (third (g.κ y))⁻¹ (p.1,e*p.2)
  let n := g.normal y
  have ht : mapPoint hg y 0 (p.1,e*p.2) =
      (n.1*z.1 - n.2*z.2,n.1*z.2+n.2*z.1) := by
    change ((Tangential.coord.symm n * Tangential.coord.symm z).re,
      (Tangential.coord.symm n * Tangential.coord.symm z).im) = _
    rw [Complex.mul_re,Complex.mul_im]
    rfl
  rw [ht]
  ext <;> simp only [tangent,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,z,Blowup.move,n,hx,hy,neg_zero,zero_div] <;> ring

def view (g : Geometry) (y : ℝ) (u : Field) : Field :=
  fun p => u (tangent g y p) / twoThirds (g.κ y)

lemma matched_view (hg : g.Admissible) (hu : Blowup.Profile g y 0 u) : Matched (view g y u) := by
  obtain ⟨e,he,ht⟩ := oriented hg y
  have hh := hu.matched hg
  rcases he with rfl|rfl
  · rw [show view g y u = scaled hg y 0 u by
      ext p; rw [view,ht,one_mul,scaled_value,div_eq_inv_mul]]
    exact hh
  rw [show view g y u = Data.rev (scaled hg y 0 u) by
    ext p; rw [view,ht,neg_one_mul,Data.rev,scaled_value,div_eq_inv_mul]]
  refine ⟨Data.rev_reg hh.1,fun p => ?_,?_⟩
  · rw [Data.rev_lap hh.1]
    exact hh.2.1 (p.1,-p.2)
  obtain ⟨C,hC⟩ := hh.2.2
  exact ⟨C,fun p _ => hC (p.1,-p.2) trivial⟩

end Tangential.TubeLimit

