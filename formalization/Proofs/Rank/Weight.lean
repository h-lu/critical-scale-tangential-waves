module
public import Proofs.Rank.Whole

/-! Separating the bounded multiplication perturbation and treating the
whole-line graph norm in the given weak domain. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set Filter

structure Weighted (u : LineJet) : Prop where
  mass : MemLp u.1 2
  der : MemLp u.2 2
  moment : Integrable (fun x => |x| *u.1 x^2)

structure Nice (g : Line) : Prop where
  cont : Continuous g
  bound : ∃ M : ℝ, ∀ x, |g x| ≤ M

variable {v g : Line} {c : Cells} {i : Input} {u : LineJet}

lemma weighted (h : LineDomain univ u) : Weighted u := by
  simp only [LineDomain,integrableOn_univ,Measure.restrict_univ] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma Weighted.congr (h : Weighted u) (he : u.1 =ᵐ[volume] v) : Weighted (v,u.2) := by
  refine ⟨h.mass.ae_eq he,h.der,h.moment.congr ?_⟩
  filter_upwards [he] with x hx
  simp [hx]

lemma Weighted.sq (h : Weighted u) : Integrable (fun x => u.1 x^2) :=
  (memLp_two_iff_integrable_sq h.mass.aestronglyMeasurable).mp h.mass
lemma Weighted.dsq (h : Weighted u) : Integrable (fun x => u.2 x^2) :=
  (memLp_two_iff_integrable_sq h.der.aestronglyMeasurable).mp h.der

lemma Weighted.pot (h : Weighted u) (hc : c.Lines) :
    Integrable (fun x => c.V x * u.1 x^2) := by
  obtain ⟨M,hM⟩ := hc.1.2.2
  have hp := hc.v₀_pos
  have hs := Real.sqrt_pos.mpr hp
  apply ((h.sq.const_mul (2*M/c.v₀)).add (h.moment.const_mul (2/Real.sqrt c.v₀/c.v₀))).mono'
    (hc.V_even.smooth.continuous.aestronglyMeasurable.mul
      h.sq.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  have h1 := (abs_le.mp (hM (x/Real.sqrt c.v₀))).2
  rw [abs_div,abs_of_pos hs] at h1
  have h2 : c.V x ≤ 2*M/c.v₀+2/Real.sqrt c.v₀/c.v₀*|x| := by
    rw [Cells.V,div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right hp]
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [h1]
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_trans zero_le_one (hc.V_min _)) (sq_nonneg _))]
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (u.1 x))]

lemma Weighted.mul (h : Weighted u) (hg : Nice g) :
    Integrable (fun x => g x * u.1 x^2) := by
  obtain ⟨M,hM⟩ := hg.bound
  apply (h.sq.const_mul M).mono' (hg.cont.aestronglyMeasurable.mul
    h.sq.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (u.1 x))]
  exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)

lemma Weighted.core (h : Weighted u) (hc : c.Lines) (hg : Nice g) :
    Integrable (fun x => (c.V x-2*g x) * u.1 x^2) := by
  simp_rw [sub_mul,mul_assoc]
  exact (h.pot hc).sub ((h.mul hg).const_mul _)

lemma Weighted.cost (h : Weighted u) (hc : c.Lines) (hg : Nice g) (z : ℝ) :
    Integrable (fun x => Rank.cost c.V g z x * u.1 x^2) := by
  unfold Rank.cost
  simp_rw [show ∀ a x : ℝ, (a-z^2-1/250)*x = a*x-(z^2+1/250)*x by intros; ring]
  exact (h.core hc hg).sub (h.sq.const_mul _)

def pairing (g : Line) (u : LineJet) := ∫ x, g x * u.1 x^2
def core (c : Cells) (u : LineJet) := lineQ univ c.V u
def proj (u : LineJet) := ∫ x, u.1 x * eGauss x

lemma Weighted.eval (h : Weighted u) (hc : c.Lines) (hg : Nice g) :
    lineQ univ (fun x => c.V x-2*g x) u = Rank.core c u - 2*pairing g u := by
  simp only [lineQ,Rank.core,pairing,Measure.restrict_univ]
  rw [integral_add h.dsq (h.core hc hg),integral_add h.dsq (h.pot hc)]
  simp_rw [sub_mul,mul_assoc]
  rw [integral_sub (h.pot hc) ((h.mul hg).const_mul _),integral_const_mul]
  ring

lemma zero_nice : Nice 0 := ⟨continuous_zero,0,fun x => by simp⟩

lemma nice_gauss (t R : ℝ) (ht : 0 ≤ t) (hr : 0 < R) :
    Nice (fun x => gaussian t x / R) := by
  refine ⟨by unfold gaussian; fun_prop,1/R,fun x => ?_⟩
  rw [abs_of_pos (div_pos (gaussian_pos _ _) hr)]
  apply div_le_div_of_nonneg_right _ hr.le
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht (sq_nonneg x)])

end Tangential.Rank
