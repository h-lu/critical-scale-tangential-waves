module
public import Proofs.Radial.Tangent

/-! The angular derivative divided by the normal coordinate. -/
@[expose] public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {V : Line} {W f : Field} {S : Set ℝ} {n : ℕ} {x : Pt}

def rot (W : Field) : Field := Prod.snd * radial W - (-dy W)
lemma second : Axial Prod.snd := ⟨contDiff_snd,fun _ _ => rfl⟩
lemma rot_reg (h : Axial W) : Axial (rot W) := (second.mul h.next).sub h.dy.neg
lemma second_x : dx Prod.snd = 0 := by ext x; simp [dx]
lemma second_y : dy Prod.snd = 1 := by ext x; simp [dy]
lemma second_lap : lap Prod.snd = 0 := by
  ext x
  unfold lap
  rw [second_x,second_y]
  simp [dy]

lemma iter_second (h : Axial f) (n : ℕ) :
    radial^[n] (Prod.snd * f) = Prod.snd * radial^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : radial Prod.snd = 0 := by ext x; simp [radial,Gamma]
    rw [Function.iterate_succ_apply',ih,radial_mul second (h.iter n),h0,zero_mul,zero_add,
      Function.iterate_succ_apply']

lemma iter_rot (h : Axial W) (n : ℕ) :
    radial^[n] (rot W) = Prod.snd * radial^[n+1] W - radial^[n] (-dy W) := by
  rw [rot,(second.mul h.next).iter_sub h.dy.neg,iter_second h.next,Function.iterate_succ_apply]

lemma lap_first (hw : PositiveCell V W) (hV : IsUpper V) (x : Pt) :
    lap (radial W) x - 2 * radial (radial W) x =
      2 * ((V x.1-W x) * radial W x + radial (liftLine V) x * W x) := by
  have h := hw.axial hV
  have he : lap W = (2 : ℝ) • (W * liftLine V) - W*W := by
    ext y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
    linarith [hw.1.2 y]
  have hh := congrFun (radial_lap h).symm x
  rw [he,radial_sub ((h.mul hV.axial).smul _) (h.mul h),
    radial_smul (h.mul hV.axial),radial_mul h hV.axial,radial_mul h h] at hh
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply,liftLine] at hh
  linarith only [hh]

lemma lap_rot (hw : PositiveCell V W) (hV : IsUpper V) :
    lap (rot W) - (2:ℝ) • radial (rot W) =
    (2:ℝ) • (rot W * (liftLine V - W)) -
    (2:ℝ) • (Prod.snd * ((-radial (liftLine V)) * W)) := by
  have h := hw.axial hV
  ext x
  rw [Pi.sub_apply,rot,lap_sub (c2 (second.mul h.next).smooth).contDiffAt
    (c2 h.dy.neg.smooth).contDiffAt,lap_mul (c2 second.smooth) (c2 h.next.smooth),
    second_x,second_y,second_lap,lap_velocity hw hV,
    radial_sub (second.mul h.next) h.dy.neg,radial_neg h.dy,radial_dy h]
  have he := iter_second h.next 1
  rw [Function.iterate_one] at he
  rw [he]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,Pi.zero_apply,
    Pi.one_apply,liftLine]
  linarith only [congrArg (fun t => x.2 * t) (lap_first hw hV x)]


lemma iter_lap_rot (hw : PositiveCell V W) (hV : IsUpper V)
    (hx : 0 ≤ x.1) (hz : 0 ≤ x.2)
    (hi : ∀ i < n, 0 ≤ radial^[i] (rot W) x) :
    lap (radial^[n] (rot W)) x - (2*↑(n+1):ℝ)*radial (radial^[n] (rot W)) x ≤
      2*(V x.1-W x)*radial^[n] (rot W) x := by
  have ha := hw.axial hV
  have hr := rot_reg ha
  have hg := hV.axial.next.neg.mul ha
  have ht := hV.axial.next.neg.prod_nonneg ha (n := n) (x := x) (fun i _ => by
    rw [hV.axial.next.iter_neg,Pi.neg_apply,← Function.iterate_succ_apply]
    exact neg_nonneg.mpr (potential_sign hV (i+1) (by omega) x hx))
    (fun i _ => deficit hw hV i x hx)
  have he := congrFun (congrArg (radial^[n]) (lap_rot hw hV)) x
  rw [hr.laplacian.iter_sub (hr.next.smul _),hr.next.iter_smul,hr.iter_lap,
    ((hr.mul (hV.axial.sub ha)).smul _).iter_sub ((second.mul hg).smul _),
    (second.mul hg).iter_smul,iter_second hg] at he
  rw [show radial^[n] (radial (rot W)) = radial (radial^[n] (rot W)) by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']] at he
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at he
  push_cast
  linarith only [he,linear_iter hw hV hr hx hi,mul_nonneg hz ht]

theorem rotation (hw : PositiveCell V W) (hV : IsUpper V) (hs : HalfStrip W S)
    (n : ℕ) : ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ radial^[n] (rot W) x := by
  have ha := hw.axial hV
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz (x : Pt) (hx : 0 ≤ x.1) (ht : x.2 ∈ S) :
        0 ≤ radial^[n] (-dy W) x + radial^[n] (rot W) x := by
      rw [iter_rot ha,Pi.sub_apply,Pi.mul_apply]
      linarith only [mul_nonneg (hs.nonneg ht) (deficit hw hV (n+1) x hx)]
    refine max_lift hw hV (Nat.succ_pos n) hs.closed ((rot_reg ha).iter n) ?_ ?_ ?_
    · obtain ⟨B,hB⟩ := bounded_lift (velocity_rapid hw hV n) (n+1)
      refine ⟨B,fun y hy ht => le_trans ?_ ((le_abs_self _).trans (hB y hy))⟩
      unfold lifted
      rw [Pi.mul_apply,Pi.mul_apply,Pi.neg_apply]
      exact mul_le_mul_of_nonneg_left (by linarith only [hz y hy ht]) (pow_nonneg hy _)
    · intro y hy ht hb
      have hv := radial_vanish (f := -dy W) (z := y.2) (fun s => by
        rw [Pi.neg_apply,hs.ends _ ht hb s,neg_zero]) n y.1
      linarith only [hz y hy.le ht,hv]
    · intro y hy ht
      exact iter_lap_rot hw hV hy.le (hs.nonneg (interior_subset ht))
        (fun i hi => ih i hi y hy.le (interior_subset ht))

end Tangential.Radial
