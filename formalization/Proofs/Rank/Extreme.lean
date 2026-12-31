module
public import Proofs.Rank.Lower
public import Proofs.Rank.Unit
public import Proofs.Rank.Budget

/-! Both inequalities for the zero perturbation and a continuum of rates. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set MeasureTheory

def sample (t : ℝ) : Line := fun s => gaussian t s / budget t

variable {c : Cells} {i : Input} {t : ℝ} {w : Box}
lemma gauss_pairing (ht : 0 ≤ t) :
    pairing (sample t) e = (1/Real.sqrt (1+5*t/12))/budget t := by
  unfold pairing
  rw [show 5*t/12 = t/(12/5) by ring,← Mixture.rho_gaussian (by norm_num) ht,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hh : eGauss x^2 = Mixture.rho (12/5) x := congrFun e_sq x
  simp only [sample,e,hh]; ring

lemma input_test (hc : c.Lines) (hr : check i = true)
    (hg : i.param ∈ Icc (1/20:ℝ) (3/2)) (ht : i.rate ≤ t) (hb : BudgetOK i t) :
    RankTest c.V (sample t) i.param (1/250) := by
  have h0 : 0 ≤ i.rate := by unfold Input.rate; positivity
  have ht0 := h0.trans ht
  have hn := nice_gauss t _ ht0 hb.1
  have hf (x : ℝ) : sample t x ≤ i.amp*gaussian i.rate x := by
    rw [sample,div_eq_inv_mul,← one_div]
    refine mul_le_mul hb.2.1 ?_ (gaussian_pos _ _).le (by unfold Input.amp; positivity)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x)]
  refine ⟨hg,?_,lower hc hn hf (by intro x; simp [sample,gaussian]) hg hr⟩
  change lineQ univ (fun x => c.V x - 2*sample t x) e ≤ _
  rw [e_weight.eval hc (show Nice (sample t) from hn),gauss_pairing ht0]
  rw [← mul_div_assoc]
  linarith only [e_core hc,hb.2.2]

lemma zero_test (hc : c.Lines) (hr : check last = true) :
    RankTest c.V 0 (3/2) (1/250) := by
  have hg : last.param ∈ Icc (1/20:ℝ) (3/2) := by rw [last_param]; norm_num
  rw [← last_param]
  refine ⟨hg,?_,lower hc zero_nice ?_ (fun _ => rfl) hg hr⟩
  · change lineQ univ (fun x => c.V x-2*(0:Line) x) e ≤ _
    rw [e_weight.eval hc zero_nice,last_param]
    simp only [pairing,Pi.zero_apply,zero_mul,integral_zero,κCone]
    linarith only [e_core hc]
  · exact fun x => mul_nonneg (by unfold Input.amp; positivity) (gaussian_pos _ _).le

def Covered (c : Cells) (n : ℕ) := ∃ γ : Line, StepRates γ ∧ Measurable γ ∧
  ∀ x : ℝ, (rateQ n : ℝ) ≤ x → 0 < budget x ∧ RankTest c.V (sample x) (γ x) (1/250)

lemma last_covered (hc : c.Lines) (hr : check last = true) : Covered c 2048 := by
  refine ⟨fun _ => last.param,⟨∅,by intros; rfl⟩,measurable_const,?_⟩
  intro x hx
  norm_num [rateQ] at hx
  exact ⟨(last_ok hx).1,input_test hc hr (by rw [last_param]; norm_num)
    (last_rate.trans_le hx) (last_ok hx)⟩

lemma extend (hc : c.Lines) (hf : Fits i w) (hr : check i = true)
    (h : Covered c w.v) : Covered c i.u := by
  classical
  obtain ⟨γ,⟨B,hB⟩,hm,hg⟩ := h
  let cut : ℝ := rateQ w.v
  refine ⟨fun x => if x < cut then i.param else γ x,⟨insert cut B,?_⟩,?_,?_⟩
  · intro x y hx hxy hgap
    dsimp only
    have ha := hgap cut (Finset.mem_insert_self ..)
    by_cases hy : y < cut
    · rw [ite_eq_left (lt_of_le_of_lt hxy hy),ite_eq_left hy]
    · have hh : ¬ x < cut := fun h1 => ha ⟨h1.le,le_of_not_gt hy⟩
      rw [ite_eq_right hh,ite_eq_right hy]
      exact hB x y hx hxy (fun b hb => hgap b (Finset.mem_insert_of_mem hb))
  · exact Measurable.ite measurableSet_Iio measurable_const hm
  · intro x hx
    dsimp only
    split
    · rename_i h1
      have hb := hf.ok ⟨hx,h1.le⟩
      exact ⟨hb.1,input_test hc hr hf.param ((rate_cast i).symm.trans_le hx) hb⟩
    · exact hg x (by exact le_of_not_gt (by assumption))

end Tangential.Rank
