module
public import Proofs.Tail.Peak

/-! Uniform estimates of the shifted, rescaled wave and all its
derivatives by the two-sided barrier for tilted fields. -/
@[expose] public noncomputable section
namespace Tangential.Tail
open Set Filter Rates Real Data
open scoped Topology ContDiff
variable {c : Cells} {ι : Type*} {F V : ι → Field} {ν C d : ℝ}

lemma tilted (hν : 0 ≤ ν) (hC : 0 < C)
    (hf : ∀ i, ContDiff ℝ 2 (F i)) (hg : ∀ i x, |F i x| ≤ C*exp (ν*|x.2|))
    (hl : ∀ i, lap (F i) = V i*F i) (hv : ∀ i x, |x.1| ≤ V i x+d) :
    Tilted ν F := by
  intro b hb
  let R := 1+b^2+4*ν^2+d
  have he (i : ι) (f : Field) (hh : ContDiff ℝ 2 f)
      (hm : ∀ x, f x ≤ C*exp (ν*|x.2|))
      (hk : lap f = V i*f) (x : Pt) :
      f x ≤ 2*(C*exp (b*R))*exp (-b*|x.1|+ν*|x.2|) := by
    rcases le_total |x.1| R with hx|hx
    · refine (hm x).trans ?_
      rw [mul_assoc (2:ℝ),mul_assoc C,← exp_add]
      have hh' : ν*|x.2| ≤ b*R+(-b*|x.1|+ν*|x.2|) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh') hC.le,
        mul_pos hC (exp_pos (ν*|x.2|))]
    obtain ⟨a,ha,hx'⟩ : ∃ a : ℝ, a^2 = 1 ∧ a*x.1 = |x.1| := by
      rcases le_total 0 x.1 with hz|hz
      · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hz]⟩
      exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hz]⟩
    have hs : x ∈ side a R := hx.trans_eq hx'.symm
    refine (linear_le hC hb ha hh hm ?_ x hs).trans ?_
    · intro y hy hy'
      have hy1 : R ≤ |y.1| := le_trans hy (le_of_sq_le_sq
        (by rw [mul_pow,ha,one_mul,sq_abs]) (abs_nonneg _))
      rw [hk,Pi.mul_apply]
      apply mul_le_mul_of_nonneg_right _ hy'.le
      unfold R at hy1
      linarith only [hv i y,hy1]
    have h1 := mul_le_mul_of_nonneg_left (both_le (-b*a) hν x)
        (show 0 ≤ C*exp (b*R) by positivity)
    rw [mul_assoc (-b),hx'] at h1
    exact h1.trans_eq (by ring)
  refine ⟨_,show 0 < 2*(C*exp (b*R)) by positivity,fun i x => abs_le.mpr ⟨?_,?_⟩⟩
  · exact neg_le.mp (he i (-(F i)) (hf i).neg (fun y => (neg_le_abs _).trans (hg i y))
      (by rw [lap_neg,hl,mul_neg]) x)
  exact he i _ (hf i) (fun y => (le_abs_self _).trans (hg i y)) (hl i) x

lemma higher (hν : 0 ≤ ν) (hC : 0 < C)
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (hg : ∀ i x, |F i x| ≤ C*exp (ν*|x.2|))
    (hl : ∀ i, lap (F i) = V i*F i) (hv : ∀ i x, |x.1| ≤ V i x+d)
    (hk : ∀ n, Higher Growth n V) (n : ℕ) : Higher (Tilted ν) n F := by
  induction n with
  | zero => exact ⟨hf,tilted hν hC (fun i => c2 (hf i)) hg hl hv⟩
  | succ n ih =>
    apply Higher.next Tilted.gradient ih
    have he : (fun i => lap (F i)) = V*F := funext hl
    rw [he]
    exact Higher.mul Tilted.add Tilted.mul (hk n) ih

def shifted (c : Cells) (W : Field) (T : ℝ) := amp c T • shift W (T/2)

lemma shifted_higher {T : ι → ℝ} {W : ι → Field} {A : ℝ} (hc : c.Lines) (hA : 0 < A)
    (hw : ∀ i, Wave c.upper (W i) (T i))
    (hp : ∀ i, amp c (T i)*proj c.φplus (W i) (T i/2) ≤ A)
    (n : ℕ) : Higher (Tilted c.μ) n (fun i => shifted c (W i) (T i)) := by
  obtain ⟨D,hD,hd⟩ := wave_bound hc
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨d,hh⟩ := hc.isUpper.confines.lower
  let Y (i) := shift (W i) (T i/2)
  have hy (i) : PositiveCell c.upper (Y i) := (hw i).1.shift _
  let Z : ι → Field := (fun _ _ => (2:ℝ)) * (fun _ => liftLine c.upper) - Y
  refine higher (V:=Z) (d:=d+B) hc.mu_pos.le (mul_pos hD hA)
    (fun i => ((hy i).smooth hc.isUpper).const_smul (amp c (T i))) ?_ ?_ ?_ ?_ n
  · intro i x
    rw [smul_eq_mul,abs_of_pos (mul_pos (amp_pos ..) ((hy i).2.2 _))]
    apply (mul_le_mul_of_nonneg_left (hd (hw i) x) (amp_pos ..).le).trans
    rw [← mul_assoc,mul_left_comm (amp c (T i)) D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) hD.le) (exp_pos _).le
  · intro i
    change lap (amp c (T i) • Y i) = Z i * (amp c (T i) • Y i)
    rw [lap_smul]
    ext x
    simp only [Z,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine]
    linear_combination -amp c (T i) * (hy i).1.2 x
  · intro i x
    simp only [Z,Pi.sub_apply,Pi.mul_apply,liftLine]
    linarith only [hh x.1,((hy i).bound x).trans (hb _ (hy i))]
  intro m
  have he := deficits hc.isUpper hB hy (fun i x _ => ((hy i).2.1.le_sup x).trans
    (hb _ (hy i))) (fun i => (hy i).smooth hc.isUpper) m
  exact Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul
    (higher_const ι 2 m) (upper ι hc.isUpper m)) (Higher.map (fun _ h => h.growth) he)

end Tangential.Tail
