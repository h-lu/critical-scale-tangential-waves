module
public import Proofs.Transverse.Domain

/-! The transverse equation at zero pairing, including the turning sections. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

variable {R V U f F : Field} {η z : ℝ} {u : Jet} {p : Line}

lemma elim (a : Translation V R U) (hz : bracket R U η u = 0) (x : Pt) :
    coordM u R x.2 * op V R x =
    coordM u R x.2 * proj R (op V R) x.2 * R x + 2 * momentum R η u x.2 * dy R x := by
  have he := a.identity x
  rw [a.scalar] at he
  have hb : proj R U x.2 * momentum R η u x.2 - deriv (proj R U) x.2 * coordM u R x.2 = 0 :=
    congrFun hz x.2
  by_cases hx : proj R U x.2 = 0
  · have hn := a.simple hx
    simp only [hx,zero_mul,zero_add] at he
    rw [hx,zero_mul,zero_sub,neg_eq_zero] at hb
    have h1 := (mul_eq_zero.mp hb).resolve_left hn
    have h2 := (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero two_ne_zero hn)
    rw [h1,h2]; ring
  apply mul_left_cancel₀ hx
  linear_combination coordM u R x.2 * he - 2*dy R x * hb

lemma second_coord (h : Reduced V R η u) (z : ℝ) :
    deriv (deriv (coordM u R)) z = coordM u (op V R) z + 2 * coordD u (dy R) z -
      (1-η) * (coordM u R z * proj R (op V R) z - coordE V R u z) := by
  rw [(h.first h.axis).2,(h.next h.axis).2]
  simp only [coordA,MovingTest.correction,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Pi.sub_apply,Pi.add_apply,h.unit,proj_normal h.axis h.unit,proj_symm (op V R) R]
  ring

def parallel (V R : Field) (u : Jet) : Line :=
  fun z => coordM u (op V R) z + 2 * coordD u (dy R) z - coordM u R z * proj R (op V R) z

lemma parallel_smooth (h : Reduced V R η u) : ContDiff ℝ ∞ (parallel V R u) :=
  (((h.smooth (h.axis.operator h.potential)).1).add
    (contDiff_const.mul (h.smooth h.axis.y).2)).sub
    ((h.smooth h.axis).1.mul (h.axis.projected (h.axis.operator h.potential)))

theorem equation (h : Reduced V R η u) (k : Realizes V R η u F)
    (a : Translation V R U) (hz : bracket R U η u = 0) (x : Pt) :
    op V (off R F) x = 4*η^2*proj (dy R) (off R F) x.2*dy R x + parallel V R u x.2*R x := by
  have hc := (h.smooth h.axis).1
  have hg := (mult_good h.axis hc).smooth
  have he : op V (off R F) x = source V R η u x - op V (transverse (coordM u R)*R) x := by
    rw [off,k.projected h h.axis]
    simp only [op,Pi.sub_apply,Pi.mul_apply,lap_sub (c2 k.smooth).contDiffAt
      (c2 hg).contDiffAt,k.eq]
    ring
  rw [he,op_prod V h.axis hc,second_coord h,(h.first h.axis).2,off_first h k]
  have hl := elim a hz x
  simp only [source,driver,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,transverse,
    parallel,momentum] at hl ⊢
  linear_combination -η * hl

end Tangential.Transverse

