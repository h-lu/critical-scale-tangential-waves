module
public import Proofs.CylStrip.Translate

/-! The localized mass operator acts by pointwise translation on every continuous periodic representative. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

lemma move_eq (b : Frame c T) (hχ : Strip T R χ) (t : Pt)
    (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f) (hp : Period f T) (hc : Continuous f)
    (hy : ⇑y =ᵐ[volume.restrict (region (some T))] χ * push f t) :
    move hχ t x = y := by
  have hi := (Lp.memLp x).ae_eq hx
  have hh (u : H T) : ‖move hχ t u-y‖ ≤ ‖hχ.pack‖ * ‖u-x‖ := by
    refine (D.embed_dense b).induction_on
      (p:=fun u => ‖move hχ t u-y‖ ≤ ‖hχ.pack‖ * ‖u-x‖) u
      (isClosed_le (((move hχ t).continuous.sub continuous_const).norm)
        (continuous_const.mul ((continuous_id.sub continuous_const).norm))) ?_
    intro v
    have hj : L2Cell (some T) (v.val-f) := v.good.l2.sub hi
    have hq : Period (v.val-f) T := congrArg₂ (·-·) v.good.period hp
    have hs : massNorm (some T) (push (v.val-f) t) = massNorm (some T) (v.val-f) :=
      (sq_eq_sq₀ (massNorm_nonneg _ _) (massNorm_nonneg _ _)).mp (by
        rw [massNorm_sq,massNorm_sq,integral_push hχ.pos hq hj])
    have he : ⇑(move hχ t (D.embed v)-y) =ᵐ[volume.restrict (region (some T))]
        χ * push (v.val-f) t := by
      rw [move_embed b]
      refine (Lp.coeFn_sub ..).trans (((read_ae hχ (smooth_core v.good) t).sub hy).trans ?_)
      exact EventuallyEq.of_eq (mul_sub _ _ _).symm
    rw [← massNorm_of_ae he,← massNorm_of_ae ((Lp.coeFn_sub ..).trans ((D.ae v).sub hx)),← hs]
    exact (massNorm_mul (push_l2 hχ.pos hq (v.good.smooth.continuous.sub hc) hj t)
      hχ.reg.continuous (a:=‖hχ.pack‖) (fun p => by
        rw [← Real.norm_eq_abs]; exact hχ.pack.norm_coe_le_norm p)).2
  simpa [sub_eq_zero] using hh x

lemma move_rep (b : Frame c T) (hχ : Strip T R χ) (t : Pt)
    (hx : ⇑x =ᵐ[volume.restrict (region (some T))] f) (hp : Period f T) (hc : Continuous f) :
    ⇑(move hχ t x) =ᵐ[volume.restrict (region (some T))] χ * push f t := by
  have hi := push_l2 hχ.pos hp hc ((Lp.memLp x).ae_eq hx) t
  have hh : L2Cell (some T) (χ * push f t) := Wall.prodL hχ.pack hi
  rw [move_eq b hχ t hx hp hc hh.coeFn_toLp]
  exact hh.coeFn_toLp

lemma move_mult (b : Frame c T) (hχ : Strip T R χ) (hζ : Strip T S ζ)
    (hp : Covers R ζ) (hm : Smooth T (m:Field)) (t : Pt) (x : H T) :
    move hχ t (Wall.mult m x) = Wall.mult (localize hζ hm t) (move hχ t x) := by
  refine (D.embed_dense b).induction_on
    (p:=fun x => move hχ t (Wall.mult m x) = Wall.mult (localize hζ hm t) (move hχ t x)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  have he := move_rep b hχ t (Wall.mult_rep m (D.ae f)) (hm.per.mul f.good.period)
    (hm.reg.continuous.mul f.good.smooth.continuous)
  rw [move_embed b]
  apply Lp.ext
  refine he.trans (EventuallyEq.trans ?_ (Wall.mult_rep _ (read_ae hχ (smooth_core f.good) t)).symm)
  filter_upwards with p
  simp only [Pi.mul_apply,push,localize_apply]
  rw [← mul_assoc,← mul_assoc,show ζ p*m (p+t)*χ p = χ p*m (p+t) by
    rw [mul_comm _ (χ p),← mul_assoc,hp.mul hχ]]

end Tangential.CylStrip
