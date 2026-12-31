module
public import Proofs.Rank.Residual
public import Proofs.Rank.Elimination

/-! The scalar multiplier t is left free throughout the elimination.
It accounts for the error in the projection, with its exact normalization. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set MeasureTheory

lemma shift_mass {m p : ℝ} (hm : |m| ≤ 14) (hp : m+3/200 ≤ p) (v l : ℝ) :
    m*l^2 + 7/1000*v^2 ≤ p*v^2 + 24514*(v-l)^2 := by
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp hm).2 (sq_nonneg (v-l))
  have hb := mul_le_mul_of_nonneg_right hp (sq_nonneg v)
  have hc := mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    (show |m| ≤ |(14:ℝ)| by simpa using hm)) (sq_nonneg (v-l))
  have hd := sq_nonneg (v+125*m*(v-l))
  linarith only [ha,hb,hc,hd]

lemma shift_pair {e j : ℝ} (hj : |e-j| ≤ 1/25000) (t v l : ℝ) :
    2*t*(e*v-j*l) - (6/5*e^2+1/500)*t^2 ≤ 1/1000000*v^2+(v-l)^2 := by
  have h1 : (e-j)^2 ≤ (1/25000:ℝ)^2 := sq_le_sq.mpr (by simpa using hj)
  have h2 : j^2 ≤ 6/5*e^2+1/2500 := by nlinarith [sq_nonneg (6*e-5*j)]
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  linarith only [h3,h4,sq_nonneg (v/1000-1000*t*(e-j)),sq_nonneg (v-l-t*j)]

def charge (x : ℝ) := 6/5*Egauss x^2 + 1/500

lemma local_bound {m p j x : ℝ} (hm : |m| ≤ 14) (hp : m+3/200 ≤ p)
    (hj : |Egauss x-j| ≤ 1/25000) (t v l : ℝ) :
    m*l^2 + 6500*(2*t*(Egauss x*v-j*l) - charge x*t^2) ≤ p*v^2 + 36864*(v-l)^2 := by
  unfold charge
  linarith only [shift_mass hm hp v l,shift_pair hj t v l,sq_nonneg v,sq_nonneg (v-l)]

lemma chord_integral (a u v y z : ℝ) :
    (∫ x in Ioc a (a+1/96), chord a u v x * chord a y z x) =
      ((2*u+v)*y + (u+2*v)*z)/576 := by
  let F := fun x => u*y*(x-a) + (slope u v*y + slope y z*u)/2*(x-a)^2 +
    slope u v*slope y z/3*(x-a)^3
  have hf (x : ℝ) : HasDerivAt F (chord a u v x * chord a y z x) x := by
    have h := (hasDerivAt_id' x).sub_const a
    convert ((h.const_mul (u*y)).add ((h.fun_pow 2).const_mul
      ((slope u v*y+slope y z*u)/2))).add
      ((h.fun_pow 3).const_mul (slope u v*slope y z/3)) using 1
    simp only [chord,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  rw [← intervalIntegral.integral_of_le (show a ≤ a+1/96 by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (((chord_cont _ _ _).mul (chord_cont _ _ _)).intervalIntegrable _ _)]
  unfold F slope; ring

def fee (m u v : ℝ) := (1/96)*slope u v^2 + m*(u^2+u*v+v^2)/288
def coeff (j k u v : ℝ) := ((2*j+k)*u+(j+2*k)*v)/576
def bill (q : Matrix) (u w : ℝ) := form q u (576000000*w)/576000000

lemma fee_eq (a m u v : ℝ) : fee m u v =
    (1/96)*slope u v^2 + ∫ x in Ioc a (a+1/96), m*chord a u v x^2 := by
  unfold fee
  simp_rw [integral_const_mul,sq,chord_integral]
  ring

lemma bill_step {i : Input} {s : Geom} {q : Matrix} (hq : Valid q)
    (hp : 0 < (transfer i s q).d) (u v w : ℝ) :
    bill (transfer i s q) v w ≤ bill q u (w+coeff s.e s.next.e u v) + fee (value i s) u v := by
  unfold transfer at hp ⊢
  dsimp only at hp ⊢
  have hh := hq.le hp u v (576000000*w)
  unfold bill fee value coeff Geom.e slope
  rw [show 576000000 * (w+((2*((s.node:ℝ)/1000000)+(s.next.node:ℝ)/1000000)*u +
      ((s.node:ℝ)/1000000+2*((s.next.node:ℝ)/1000000))*v)/576) =
      576000000*w+↑(↑(2*s.node+s.next.node:ℕ):ℤ)*u+↑(↑(s.node+2*s.next.node:ℕ):ℤ)*v by
        push_cast; ring]
  norm_num only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at hh
  norm_num [P,H] at hh ⊢
  linarith only [hh]

end Tangential.Rank
