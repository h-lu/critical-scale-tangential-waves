module
public import Proofs.Chart.Expand

/-! Passing back from rational coefficients to the prescribed
potential and exact kinetic energy. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Galerkin Real Tangential.Small
variable {V : Line} {v : Data} {s : Bool} {t u : ℝ}

def offset (V : Line) (p : Pt) (a b : ℝ) :=
  (π^2/81-Q/(D:ℝ))*a + 2*(V (9*p.1)-Upper.val p.1)*b

lemma offset_le (hv : IsUpper V) {p : Pt} (hp : p ∈ box) {a b m : ℝ}
    (hm : 0 ≤ m) (ha : |a| ≤ 1000*m) (hb : |b| ≤ 34/10*m) :
    |offset V p a b| ≤ 21/10^8*m := by
  have he := Upper.approx hv (show p.1 ∈ Set.Icc (0:ℝ) 1 from ⟨hp.1.1.le,hp.1.2.le⟩)
  rw [abs_sub_comm] at he
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul Q_err ha (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hb
      (abs_nonneg _) (by positivity))).trans (by linarith only [hm])

lemma offset_cont (hv : IsUpper V) {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => offset V p (f p) (g p)) := by
  have hh : Continuous Upper.val := continuous_iff_continuousAt.mpr fun x =>
    (Upper.val_D x).continuousAt
  exact (continuous_const.mul hf).add ((continuous_const.mul ((hv.continuous.comp
    (continuous_const.mul continuous_fst)).sub (hh.comp continuous_fst))).mul hg)

lemma upper_even (x : ℝ) : Upper.val (-x) = Upper.val x := by
  rw [Upper.val,Upper.val,neg_sq,mul_neg,line_even]

namespace Data

def diff (v : Data) (V : Line) (s : Bool) (t : ℝ) : Field :=
  fun p => offset V p (v.W s normal t p) (v.W s unit t p)

lemma diff_cont (v : Data) (hv : IsUpper V) (s : Bool) (t : ℝ) :
    Continuous (v.diff V s t) := offset_cont hv (v.cont ..) (v.cont ..)

lemma diff_even (v : Data) (hv : IsUpper V) (s : Bool) (t : ℝ) :
    Tangential.Data.Even (v.diff V s t) := by
  intro x y
  simp only [diff,offset,v.even _ _ _ x y,mul_neg,hv.even,upper_even]

def changeV (v : Data) (hv : IsUpper V) (s : Bool) (t : ℝ) := place (v.diff_cont hv s t)

lemma change_le (h : v.Checked s) (hv : IsUpper V) (ht : t ∈ seg) :
    ‖v.changeV hv s t‖ ≤ 24/10^7 := by
  refine (place_upper (v.diff_cont hv s t) (v.diff_even hv s t)
    (A:=21/10^8*1) (by norm_num) ?_).trans (by norm_num)
  intro p hp
  exact offset_le hv hp zero_le_one ((W_normal h ht p).trans (by norm_num))
    ((W_bound h ht p).trans (by cases s <;> norm_num [boxSize]))

lemma change_lip (h : v.Checked s) (hv : IsUpper V) (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖v.changeV hv s t - v.changeV hv s u‖ ≤ 24/10^7*|t-u| := by
  have hc := (v.diff_cont hv s t).sub (v.diff_cont hv s u)
  have he : v.changeV hv s t - v.changeV hv s u = place hc := by
    apply ((placed (v.diff_cont hv s t)).sub (placed (v.diff_cont hv s u))).eq
    rw [show physical 1 (v.diff V s t) - physical 1 (v.diff V s u) =
        physical 1 (v.diff V s t - v.diff V s u) by
      ext p; simp only [Pi.sub_apply,physical_apply]; split <;> simp]
    exact placed _
  rw [he]
  refine (place_upper hc (fun x y => congrArg₂ (·-·) (v.diff_even hv s t x y)
    (v.diff_even hv s u x y)) (A:=21/10^8*|t-u|) (by positivity) ?_).trans
      (by linarith only [abs_nonneg (t-u)])
  intro p hp
  have hi : (v.diff V s t-v.diff V s u) p = offset V p
      (v.W s normal t p-v.W s normal u p) (v.W s unit t p-v.W s unit u p) := by
    simp only [Pi.sub_apply,diff,offset,mul_sub]
    ring
  rw [hi]
  exact offset_le hv hp (abs_nonneg _) (W_normal_lip h ht hu p)
    ((W_lip h ht hu p).trans (by linarith only [abs_nonneg (t-u)]))

end Data
end Tangential.Certificate.Chart
