module
public import Proofs.Graph.Equation

/-! The adjoint identity and identification of the inverse on the
maximal classical L² domain, without assuming derivative bounds. -/
public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped RealInnerProductSpace
variable {T : ℝ} {c : Cells} {f g : Field} {V : Line}

lemma green_A (h : ContDiff ℝ 2 f) (ha : Allowed (some T) f) (hi : L2Cell (some T) f)
    (hj : L2Cell (some T) (A V f)) (hg : Core T g) (hV : IsUpper V) :
    pair (some T) f (A V g) = pair (some T) (A V f) g := by
  let w := f * A V g - A V f * g
  have h1 := hi.integrable_mul (hg.operator hV).l2
  have h2 := hj.integrable_mul hg.l2
  have he : ∀ x, lap f x * g x - f x * lap g x = w x := by
    intro x
    simp only [w,A,Pi.mul_apply,Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hz := green_zero h (c2 hg.smooth) ha ⟨ha.1,hg.period⟩ hi (hg.form ha.1) (h1.sub h2) he
  rw [integral_sub' h1 h2] at hz
  exact sub_eq_zero.mp hz

namespace Galerkin.Frame
variable (b : Frame c T)

lemma R_green (x y : H T) : ⟪b.R x, y⟫ = ⟪x,b.R y⟫ := by
  refine b.input_dense.induction_on (p:=fun z => ⟪b.R z,y⟫ = ⟪z,b.R y⟫) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine b.input_dense.induction_on (p:=fun z => ⟪b.R (b.input u),z⟫ = ⟪b.input u,b.R z⟫) y
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [b.R_input,b.R_input,pair_of_ae (D.ae u) (b.input_ae v),pair_of_ae (b.input_ae u) (D.ae v)]
  exact green_A (c2 u.good.smooth) ⟨b.pos,u.good.period⟩ u.good.l2
    (u.good.operator b.lines.isUpper).l2 v.good b.lines.isUpper

lemma ext_inner {x y : H T} (h : ∀ u, ⟪x,b.input u⟫ = ⟪y,b.input u⟫) : x = y := by
  have he : ⟪x,x-y⟫ = ⟪y,x-y⟫ := b.input_dense.induction_on
    (p:=fun z => ⟪x,z⟫ = ⟪y,z⟫) _ (isClosed_eq (by fun_prop) (by fun_prop)) h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_sub_left,he,sub_self] : ⟪x-y,x-y⟫ = 0))

lemma R_injective : Function.Injective b.R := by
  intro x y h
  apply b.ext_inner
  intro u
  change ⟪x,D.embed (b.opCore u)⟫ = ⟪y,D.embed (b.opCore u)⟫
  rw [← b.R_input,← b.R_green,h,b.R_green]

lemma B_injective : Function.Injective (fun x => (b.B x : Field)) := by
  intro x y h
  exact b.R_injective (Lp.ext ((b.R_ae x).trans
    ((EventuallyEq.of_eq h).trans (b.R_ae y).symm)))

lemma B_of_image (h : ContDiff ℝ 2 f) (hp : Period f T) (hi : L2Cell (some T) f)
    {x : H T} (hj : (x : Field) =ᵐ[volume.restrict (region (some T))] A c.upper f) :
    (b.B x : Field) = f := by
  have he : b.R x = hi.toLp f := by
    apply b.ext_inner
    intro u
    rw [b.R_green,b.R_input,pair_of_ae hj (D.ae u),pair_of_ae hi.coeFn_toLp (b.input_ae u)]
    exact (green_A h ⟨b.pos,hp⟩ hi ((Lp.memLp x).ae_eq hj) u.good b.lines.isUpper).symm
  have hh := b.R_ae x
  rw [he] at hh
  apply sub_eq_zero.mp
  have ha : Allowed (some T) ((b.B x : Field)-f) :=
    ⟨b.pos,congrArg₂ (·-·) (b.period x) hp⟩
  exact ha.eq_zero ((b.B x).continuous.sub h.continuous) (by
    filter_upwards [hh.symm.trans hi.coeFn_toLp] with p hh'
    exact sub_eq_zero.mpr hh')

lemma prod_green (x y z : H T) : ⟪b.prod x y, b.R z⟫ = ⟪b.R y,b.prod x z⟫ := by
  rw [pair_of_ae (b.prod_ae x y) (b.R_ae z),pair_of_ae (b.R_ae y) (b.prod_ae x z)]
  exact integral_congr_ae (.of_forall fun p => by simp only [Pi.mul_apply]; ring)

end Galerkin.Frame
end Tangential

