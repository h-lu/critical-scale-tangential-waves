module
public import Proofs.Barrier.Radius

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {d h : ℝ} {x : Pt} {u : Field}

def charge (d K h t : ℝ) := d/4 * Real.exp (K*t/h)

lemma edge_smooth (d K h : ℝ) : ContDiff ℝ ∞ (edge d K h) := by
  unfold edge;fun_prop

lemma charge_der (d K h t : ℝ) :
    HasDerivAt (charge d K h) (K * charge d K h t / h) t := by
  convert! ((((hasDerivAt_id' t).const_mul K).div_const h).exp.const_mul (d/4)) using 1
  unfold charge
  ring

lemma edge_der (hh : 0 < h) (d K t : ℝ) :
    HasDerivAt (edge d K h) (K * charge d K h t) t := by
  convert! (charge_der d K h t).const_mul h using 1
  field_simp

lemma edge_second (h d K t : ℝ) :
    HasDerivAt (fun z => K * charge d K h z) (K^2 * charge d K h t / h) t := by
  convert! (charge_der d K h t).const_mul K using 1
  ring

lemma charge_range (hd : 0 < d) {K t : ℝ} (hk : 0 < K) (hh : 0 < h) (ht : t ≤ 0) :
    charge d K h t ∈ Icc 0 (d/4) :=
  ⟨by unfold charge;positivity,
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le ht) hh.le))⟩

lemma charge_zero (d K h : ℝ) : charge d K h 0 = d/4 := by simp [charge]

lemma lap_round (hd : 0 < d) (hh : 0 < h) (hu : ContDiffAt ℝ 2 u x) :
    h * lap (round d h ∘ u) x =
      d^2/R d (u x/h)^3 * gradSq u x + h * slope d (u x/h) * lap u x := by
  rw [lap_comp hu (round_der hd hh) (round_second hd h)]
  field_simp

lemma lap_edge (hh : 0 < h) (d K : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    h * lap (edge d K h ∘ u) x =
      charge d K h (u x) * (K^2 * gradSq u x + h*K * lap u x) := by
  rw [lap_comp hu (edge_der hh d K) (edge_second h d K)]
  field_simp

end Tangential.Wall.Barrier
