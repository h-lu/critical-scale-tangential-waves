module
public import Proofs.Rank.Element
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Gaussian mass and projection error on the ray. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set MeasureTheory

lemma split_right {f : Line} (h : Integrable f) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ioi a, f x) = (∫ x in Ioc a b, f x)+(∫ x in Ioi b, f x) := by
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    h.integrableOn h.integrableOn]

lemma even_integral {f : Line} (h : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2*(∫ x in Ioi (0:ℝ), f x) := by
  have hh := integral_comp_neg_Ioi 0 f
  simp only [neg_zero,he] at hh
  rw [← setIntegral_univ,← Iic_union_Ioi (a := (0:ℝ)),setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi h.integrableOn h.integrableOn,← hh,two_mul]

def B := ∫ x in Ioi (0:ℝ), Egauss x^2

lemma E_symm (x : ℝ) : Egauss (-x) = Egauss x := by simp [Egauss]
lemma E_int : Integrable Egauss := by
  rw [E_eq]; exact (gaussian_decay (b := 6/5) (by norm_num)).slice 0
lemma E_sq : (fun x => Egauss x^2) = gaussian (12/5) := by
  ext x
  unfold Egauss gaussian
  rw [sq,← Real.exp_add]; congr 1; ring
lemma E_sq_int : Integrable (fun x => Egauss x^2) := by
  rw [E_sq]; exact (gaussian_decay (b := 12/5) (by norm_num)).slice 0
lemma E_l2 : MemLp Egauss 2 :=
  (memLp_two_iff_integrable_sq E_cont.aestronglyMeasurable).mpr E_sq_int
lemma E_norm : (∫ x, Egauss x^2) = 2*B :=
  even_integral E_sq_int fun x => by rw [E_symm]

lemma B_eval : 2*B = Real.sqrt (tau/(12/5)) := by
  rw [← E_norm]
  exact congrArg (fun f : Line => ∫ x, f x) E_sq |>.trans (gaussian_int _)
lemma B_pos : 0 < B := by
  have : 0 < 2*B := by rw [B_eval,tau]; positivity
  linarith
lemma B_le : B ≤ 81/100 := by
  have : Real.sqrt (tau/(12/5)) ≤ 2*(81/100) := by
    rw [Real.sqrt_le_iff,tau]
    exact ⟨by norm_num,by linarith [Real.pi_lt_d4]⟩
  linarith [B_eval]

lemma E_total : (∫ x, Egauss x) ≤ 3 := by
  rw [E_eq,gaussian_int,Real.sqrt_le_iff,tau]
  exact ⟨by norm_num,by linarith [Real.pi_lt_d2]⟩

def cap (a : ℝ) := 6/5*(∫ x in Ioi a, Egauss x^2) + (6-a)/500 + 1/250

lemma cap_zero : cap 0 ≤ 1 := by
  unfold cap; change 6/5*B + _ + _ ≤ _
  linarith [B_le]

lemma charge_cont : Continuous charge := by unfold charge; have := E_cont; fun_prop

lemma charge_int {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ioc a b, charge x) = cap a-cap b := by
  unfold charge cap
  rw [integral_add ((E_sq_int.integrableOn).const_mul _)
    (continuous_const.integrableOn_Ioc (f := fun _ : ℝ => (1/500:ℝ))),
    integral_const_mul,setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul,split_right E_sq_int hab]
  ring

lemma E_tail {a : ℝ} (ha : 0 ≤ a) (he : Egauss a ≤ 1/1000000000) :
    (∫ x in Ioi a, Egauss x^2) ≤ 3/1000000000 := by
  have hl : (∫ x in Ioi a, Egauss x^2) ≤ (∫ x in Ioi a, 1/1000000000*Egauss x) := by
    apply setIntegral_mono_on E_sq_int.integrableOn (E_int.const_mul _).integrableOn measurableSet_Ioi
    intro x hx
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (E_pos _).le
    refine le_trans ?_ he
    apply Real.exp_le_exp.mpr
    nlinarith [sq_le_sq₀ ha (ha.trans (le_of_lt hx)) |>.mpr (le_of_lt hx)]
  rw [integral_const_mul] at hl
  have hh := setIntegral_le_integral E_int (s := Ioi a)
    (Filter.Eventually.of_forall fun x => (E_pos x).le)
  linarith [E_total]

end Tangential.Rank
