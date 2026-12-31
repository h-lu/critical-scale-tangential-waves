module
public import Proofs.TrialBound.Uniform
public import Proofs.TrialBound.Angular

/-! Both chart equations with the exact normal potential and the original kinetic coefficient. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart Tangential.Small Spectral

def rhs (V : Line) (s : Bool) (t : ℝ) : Field := fun p =>
  π^2/81*chart.W s normal t p + chart.freq t*chart.W s angle t p +
    (2*V (9*p.1) - d s*chart.W false unit t p)*chart.W s unit t p -
      z s t*(chart.W true unit t p)^2

def err (V : Line) (s : Bool) (t : ℝ) := physical 1 (rhs V s t)

variable {V : Line}
lemma err_eq (V : Line) (s : Bool) (t : ℝ) :
    err V s t = physical 1 (chart.residual s t) + physical 1 (chart.diff V s t) := by
  ext p
  simp only [err,rhs,Pi.add_apply,physical_apply,Chart.Data.residual,Chart.Data.diff,Chart.offset]
  split <;> ring

lemma err_profile (hv : IsUpper V) (s : Bool) (t : ℝ) :
    Profile (valid.approx s t + chart.changeV hv s t) (err V s t) := by
  refine ⟨?_,rhs V s t,?_,?_,?_,rfl⟩
  · rw [err_eq]
    exact (valid.rep s t).add (placed (chart.diff_cont hv s t))
  · have hc := chart.cont
    have hh : Continuous (fun p : Pt => V (9*p.1)) :=
      hv.continuous.comp (continuous_const.mul continuous_fst)
    exact ((((hc s normal t).const_mul (π^2/81)).add ((hc s angle t).const_mul (chart.freq t))).add
      (((hh.const_mul 2).sub ((hc false unit t).const_mul (d s))).mul (hc s unit t))).sub
      (((hc true unit t).pow 2).const_mul (z s t))
  · intro x y
    simp only [rhs,mul_neg,hv.even,chart.even _ _ _ x y]
  intro x y
  have hm (k : Bool) := ((verified k).modes t).toModes
  have he (k : Bool) := mirror.of_even (hm k).per (hm k).axial
  simp only [rhs,mirror_x (hm s) x y,mirror_y (hm s) x y,he false x y,he s x y,he true x y]

lemma err_diff (V : Line) (s : Bool) (p : Pt) :
    Differentiable ℝ (fun u => err V s u p) := by
  refine physical_diff (F:=rhs V s) (fun q => ?_) p
  have hc (k : Bool) (f : ℕ → ℕ → ℤ) := W_diff k f q
  have hz : Differentiable ℝ (z s) := by
    cases s
    · exact differentiable_id
    exact differentiable_const _
  have hh := freq_diff
  unfold rhs
  fun_prop

lemma err_x (V : Line) :
    Trials.R₁ V (curve false) (curve true) chart.freq = err V false := by
  ext t p
  have hm := verifiedX.modes t
  simp only [Trials.R₁,Trials.D,value,angular_eq]
  simp only [curve,graphJet,Chart.Data.w,
    hm.xx_phys,Pi.smul_apply,smul_eq_mul,err,physical_apply,rhs,d,z,one_mul]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
    norm_num
    ring
  ring

lemma err_y (V : Line) :
    Trials.R₂ V (curve false) (curve true) chart.freq = err V true := by
  ext t p
  have hm := verifiedY.modes t
  simp only [Trials.R₂,Trials.D,value,angular_eq]
  simp only [curve,graphJet,Chart.Data.w,
    hm.xx_phys,Pi.smul_apply,smul_eq_mul,err,physical_apply,rhs,d,z,one_mul]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
    norm_num
    ring
  ring

end Tangential.Certificate.TrialBound
