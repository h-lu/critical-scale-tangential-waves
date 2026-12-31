module
public import Proofs.Data.Tail

/-! A two-sided exponential barrier and elliptic bootstrapping for a
difference field. No smallness of the growth rate is needed here. -/
@[expose] public noncomputable section
namespace Tangential
open Set Rates
open scoped ContDiff
variable {D w u : Field} {ν : ℝ} {c : Cells}

def meanPotential (c : Cells) (w u : Field) : Field := liftLine c.V - w - u

lemma Cells.Lines.V_growth (hc : c.Lines) (n : ℕ) :
    Higher Growth n (fun _ : Unit => liftLine c.V) := by
  rw [Cells.V_scale]
  exact (Rates.upper Unit hc.isUpper n).dilate_growth _ _

lemma Cells.Lines.mean_growth (hc : c.Lines)
    (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u) (n : ℕ) :
    Higher Growth n (fun _ : Unit => meanPotential c w u) :=
  Higher.sub Growth.sub (Higher.sub Growth.sub (hc.V_growth _)
    (Higher.map (fun _ h => h.growth) (hw.higher hc n)))
    (Higher.map (fun _ h => h.growth) (hu.higher hc n))

namespace Cells.DifferenceField
variable (hD : c.DifferenceField w u ν D)
include hD

lemma eq : lap D = meanPotential c w u * D := by
  ext x
  simp only [meanPotential,Pi.mul_apply,Pi.sub_apply,liftLine]
  linarith only [hD.2.1 x]

lemma smooth (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u) :
    ContDiff ℝ ∞ D := by
  let P := meanPotential c w u
  have hp : ContDiff ℝ ∞ P := (hc.mean_growth hw hu 0).1 ()
  have hf : ContDiff ℝ ∞ (fun x : ℂ × ℝ => P (coord x.1)*x.2) :=
    (hp.comp (coord.contDiff.comp contDiff_fst)).mul contDiff_snd
  exact semilinear_smooth hD.1 hf (fun _ => by rw [hD.eq]; rfl)

open Data in
lemma decay (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u)
    (hν : 0 ≤ ν) : Tilted ν (fun _ : Unit => D) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := hD.2.2
  obtain ⟨A,hA⟩ := hw.1
  obtain ⟨B,hB⟩ := hu.1
  let R := 2*(1+b^2+4*ν^2+A+B)
  have hp (x : Pt) (hx : R ≤ |x.1|) : 1+b^2+4*ν^2 ≤ meanPotential c w u x := by
    have hh : |x.1|/2 ≤ c.V x.1 :=
      le_trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_abs x.1,sq_nonneg x.1])) (hc.V_linear _)
    unfold R at hx
    simp only [meanPotential,Pi.sub_apply,liftLine]
    linarith only [hx,hh,le_abs_self (w x),le_abs_self (u x),hA x trivial,hB x trivial]
  have he (f : Field) (hf : ContDiff ℝ 2 f) (hg : ∀ x, f x ≤ C*Real.exp (ν*|x.2|))
      (hl : lap f = meanPotential c w u * f) (x : Pt) :
      f x ≤ 2*(C*Real.exp (b*R))*Real.exp (-b*|x.1|+ν*|x.2|) := by
    rcases le_total |x.1| R with hx|hx
    · refine (hg x).trans ?_
      rw [mul_assoc (2:ℝ),mul_assoc C,← Real.exp_add]
      have hh : ν*|x.2| ≤ b*R+(-b*|x.1|+ν*|x.2|) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hC.le,
        mul_pos hC (Real.exp_pos (ν*|x.2|))]
    obtain ⟨a,ha,hx'⟩ : ∃ a : ℝ, a^2 = 1 ∧ a*x.1 = |x.1| := by
      rcases le_total 0 x.1 with hz|hz
      · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hz]⟩
      exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hz]⟩
    have hh : x ∈ side a R := hx.trans_eq hx'.symm
    refine (linear_le hC hb ha hf hg ?_ x hh).trans ?_
    · intro y hy hy'
      have hy1 : R ≤ |y.1| := by
        have hm : a*y.1 ≤ |y.1| := le_of_sq_le_sq
          (by rw [mul_pow,ha,one_mul,sq_abs]) (abs_nonneg _)
        exact le_trans hy hm
      rw [hl,Pi.mul_apply]
      exact mul_le_mul_of_nonneg_right (hp y hy1) hy'.le
    · have h1 := mul_le_mul_of_nonneg_left (both_le (-b*a) hν x)
        (show 0 ≤ C*Real.exp (b*R) by positivity)
      rw [mul_assoc (-b),hx'] at h1
      exact h1.trans_eq (by ring)
  refine ⟨_,show 0 < 2*(C*Real.exp (b*R)) by positivity,fun i x => abs_le.mpr ⟨?_,?_⟩⟩
  · have hn : lap (-D) = meanPotential c w u * (-D) := by rw [lap_neg,hD.eq,mul_neg]
    exact neg_le.mp (he (-D) hD.1.neg (fun y => (neg_le_abs _).trans (h y)) hn x)
  · exact he D hD.1 (fun y => (le_abs_self _).trans (h y)) hD.eq x

lemma higher (hc : c.Lines) (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u)
    (hν : 0 ≤ ν) (n : ℕ) : Higher (Tilted ν) n (fun _ : Unit => D) := by
  induction n with
  | zero => exact ⟨fun _ => hD.smooth hc hw hu,hD.decay hc hw hu hν⟩
  | succ n ih =>
    apply Higher.next Tilted.gradient ih
    simp only [hD.eq]
    exact Higher.mul Tilted.add Tilted.mul (hc.mean_growth hw hu n) ih

end Cells.DifferenceField
end Tangential
