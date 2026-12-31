module
public import Proofs.GrowingSmooth.Projection

/-! Translation along the profile, including the simple zeros of its signed length. -/
@[expose] public noncomputable section
namespace Tangential.GrowingFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth

structure Translation (V R U : Field) : Prop where
  potential : Moderate V
  frame : Frame U R
  rapid : SmoothRapid U
  eq : lap U = V*U

variable {V R U f W : Field} {c : Cells} {p : Line} {z : ℝ}

lemma translation (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hv : Varies W) (hr : Direction c W R) :
    Translation (potential c W) R (dy (c.normalized W)) := by
  have h := hc.normalized hw
  have hh : SmoothRapid (c.normalized W) := h.higher hc
  have hs := hh.smooth.differentiable (by simp)
  have hl : Differentiable ℝ (liftLine c.V) := ((hc.V_growth 0).1 ()).differentiable (by simp)
  refine ⟨potential_moderate hc hw,hr.frame hv,hh.y,?_⟩
  rw [lap_dy hh.smooth,h.equation,dy_mul hs (hl.sub hs),dy_sub hl hs,dy_line]
  ext x
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,liftLine,potential]
  ring

lemma op_prod (V : Field) (hf : Good f) (hp : ContDiff ℝ ∞ p) (x : Pt) :
    op V (transverse p*f) x = p x.2 * op V f x - deriv (deriv p) x.2 * f x -
      2 * deriv p x.2 * dy f x := by
  have ht : ContDiff ℝ ∞ (transverse p) := hp.comp contDiff_snd
  have hl : lap (transverse p) = transverse (deriv (deriv p)) := by
    simp only [lap,dx_transverse,dx_zero,zero_add,dy_transverse]
  simp only [op,Pi.sub_apply,Pi.mul_apply,lap_mul (c2 ht) (c2 hf.smooth),
    hl,dx_transverse,Pi.zero_apply,dy_transverse,transverse]
  ring

namespace Translation

lemma axis (h : Translation V R U) : Good R := of_atlas (h.frame.atlas h.rapid)

lemma signed (h : Translation V R U) : ContDiff ℝ ∞ (proj R U) :=
  h.axis.projected (good_of_rapid h.rapid)

lemma aligned (h : Translation V R U) (x : Pt) : U x = proj R U x.2 * R x := by
  obtain ⟨a,ha,_⟩ := h.frame.aligned x.2
  have he : proj R U x.2 = a := by
    unfold proj
    simp only [ha,mul_assoc,integral_const_mul]
    exact (congrArg (a*·) (h.frame.unit x.2)).trans (mul_one _)
  rw [he]
  exact ha x.1

lemma split (h : Translation V R U) : U = transverse (proj R U)*R :=
  funext h.aligned

lemma slope (h : Translation V R U) (x : Pt) :
    dy U x = deriv (proj R U) x.2 * R x + proj R U x.2 * dy R x := by
  have hd : Differentiable ℝ (transverse (proj R U)) :=
    (h.signed.comp contDiff_snd).differentiable (by simp)
  conv_lhs => rw [h.split,dy_mul hd h.axis.diff,dy_transverse]
  rfl

lemma simple (h : Translation V R U) (hz : proj R U z = 0) : deriv (proj R U) z ≠ 0 := by
  obtain ⟨a,ha,hb⟩ := h.frame.aligned z
  have he := (ha 0).symm.trans (h.aligned (0,z))
  rw [hz,zero_mul] at he
  obtain ⟨b,hb,heq⟩ := hb ((mul_eq_zero.mp he).resolve_right (h.frame.pos _).ne')
  intro hd
  have hh := (heq 0).symm.trans (h.slope (0,z))
  simp only [hd,hz,zero_mul,add_zero] at hh
  exact mul_ne_zero hb (h.frame.pos _).ne' hh

lemma identity (h : Translation V R U) (x : Pt) :
    proj R U x.2 * op V R x =
      deriv (deriv (proj R U)) x.2 * R x + 2 * deriv (proj R U) x.2 * dy R x := by
  have hh := op_prod V h.axis h.signed x
  rw [← h.split,op,h.eq,sub_self,Pi.zero_apply] at hh
  linarith only [hh]

end Translation

end Tangential.GrowingFlux

