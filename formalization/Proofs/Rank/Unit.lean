module
public import Proofs.Rank.Weight

/-! Moments of the normalized vector used in both inequalities. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set Filter

def e : LineJet := (eGauss,deriv eGauss)

lemma e_decay : NormalDecay (liftLine eGauss) := by
  unfold eGauss
  rw [E_eq]
  exact (gaussian_decay (b := 6/5) (by norm_num)).div _

lemma e_cont : Continuous eGauss := E_cont.div_const _

lemma e_deriv (x : ℝ) : HasDerivAt eGauss (-(6/5)*x*eGauss x) x := by
  unfold eGauss
  convert (E_deriv x).div_const (Real.sqrt (∫ t, Egauss t^2)) using 1
  ring

lemma e_sq : (fun s => eGauss s^2) = Mixture.rho (12/5) := by
  ext x
  rw [eGauss,div_pow,E_norm,Real.sq_sqrt (by have := B_pos; positivity),B_eval]
  change (fun x => Egauss x^2) x / _ = _
  rw [E_sq,Mixture.rho,div_eq_inv_mul,← Real.sqrt_inv,inv_div]

lemma e_total : (∫ x, eGauss x^2) = 1 := by
  exact (congrArg (fun f : Line => ∫ x, f x) e_sq).trans (Mixture.rho_total (by norm_num))

lemma e_l2 : MemLp eGauss 2 :=
  (memLp_two_iff_integrable_sq e_cont.aestronglyMeasurable).mpr (e_decay.sq.slice 0)

lemma e_second_int : Integrable (fun x : ℝ => x^2*eGauss x^2) :=
  (e_decay.sq.mul_left (NormalBound.fst.pow 2)).slice 0

lemma d_sq (x : ℝ) : deriv eGauss x^2 = 36/25*(x^2*eGauss x^2) := by
  rw [(e_deriv _).deriv]; ring

lemma e_weight : Weighted e := by
  refine ⟨e_l2,?_,(e_decay.sq.mul_left NormalBound.abs_fst).slice 0⟩
  have hd : deriv eGauss = fun x => -(6/5)*x*eGauss x := funext fun x => (e_deriv _).deriv
  have hc : Continuous (deriv eGauss) := by rw [hd]; have := e_cont; fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp_rw [d_sq]
  exact e_second_int.const_mul _

lemma e_second : (∫ x : ℝ, x^2*eGauss x^2) = 5/12 := by
  have hd (x : ℝ) : HasDerivAt (fun x => x*eGauss x^2)
      (eGauss x^2 - 12/5*(x^2*eGauss x^2)) x := by
    convert (hasDerivAt_id' x).mul ((e_deriv x).fun_pow 2) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring
  have hs : Integrable (fun x => eGauss x^2) := e_decay.sq.slice 0
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hs.sub (e_second_int.const_mul _)) ((e_decay.sq.mul_left NormalBound.fst).slice 0)
  rw [integral_sub hs (e_second_int.const_mul _),integral_const_mul,e_total] at hh
  linarith only [hh]

lemma e_core {c : Cells} (hc : c.Lines) : core c e ≤ 409/240 := by
  have hu : (∫ x, c.V x * eGauss x^2) ≤
      ∫ x, eGauss x^2 + 1/4*(x^2*eGauss x^2) := by
    have hp : Integrable (fun x => c.V x * eGauss x^2) := e_weight.pot hc
    apply integral_mono hp ((e_weight.sq).add (e_second_int.const_mul _))
    intro x
    simp only [Pi.add_apply,e]
    linarith only [mul_le_mul_of_nonneg_right (hc.V_upper x) (sq_nonneg (eGauss x))]
  have hs : Integrable (fun x => eGauss x^2) := e_decay.sq.slice 0
  rw [integral_add hs (e_second_int.const_mul _),integral_const_mul,e_total,e_second] at hu
  unfold core lineQ
  rw [Measure.restrict_univ,integral_add e_weight.dsq (e_weight.pot hc)]
  simp only [e,d_sq,integral_const_mul,e_second]
  linarith only [hu]

lemma proj_le {u : LineJet} (h : Weighted u) : proj u ^ 2 ≤ lineMass univ u := by
  let p := proj u
  have hi : Integrable (fun x => u.1 x*eGauss x) := h.mass.integrable_mul e_l2
  have hs : Integrable (fun x => eGauss x^2) := e_decay.sq.slice 0
  have hn : 0 ≤ ∫ x, u.1 x^2-2*p*(u.1 x*eGauss x)+p^2*eGauss x^2 :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (u.1 x-p*eGauss x)]
  have hk : Integrable (fun x => u.1 x^2-2*p*(u.1 x*eGauss x)) := h.sq.sub (hi.const_mul _)
  rw [integral_add hk (hs.const_mul _),integral_sub h.sq (hi.const_mul _),
    integral_const_mul,integral_const_mul,e_total] at hn
  unfold lineMass
  rw [Measure.restrict_univ]
  unfold p at hn
  unfold proj at hn ⊢
  linarith only [hn]

end Tangential.Rank
