module
public import Proofs.Frequency.Slope

/-! Analytic signed square root through a simple zero. This
extension is needed for analyticity in the square root of action. -/
public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology

lemma analytic_pos_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have he : r^2 = x := Real.sq_sqrt hx.le
  have ha : AnalyticAt ℝ (fun y : ℝ => y^2) r := analyticAt_id.pow _
  have hd : HasDerivAt (fun y : ℝ => y^2) (2*r) r := by
    simpa using hasDerivAt_pow 2 r
  exact (inverse_analytic (g:=Real.sqrt) (Ioi_mem_nhds hr) ha hd
    (mul_pos zero_lt_two hr).ne' he (fun _ h => Real.sqrt_sq (le_of_lt h))).1

lemma signed_sqrt {u : Line} {d : ℝ} (ha : AnalyticAt ℝ u 0) (h0 : u 0 = 0)
    (hd : HasDerivAt u d 0) (hp : 0 < d) :
    ∃ r : Line, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0:ℝ), r a ^ 2 = u (a^2) ∧ (0 ≤ a → r a = Real.sqrt (u (a^2))) := by
  obtain ⟨g,hg,he⟩ := analytic_first ha
  simp only [h0,zero_add,smul_eq_mul] at he
  have hv : 0 < g 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).fun_mul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    simpa using hp.trans_eq (hd.unique hh)
  have hs : AnalyticAt ℝ (fun a : ℝ => a^2) 0 := analyticAt_id.pow _
  have hgs := (analytic_pos_sqrt hv).comp hg
  have ha' : AnalyticAt ℝ (fun a : ℝ => Real.sqrt (g (a^2))) 0 := by
    have ht : AnalyticAt ℝ (Real.sqrt ∘ g) ((0:ℝ)^2) := by simpa using hgs
    exact ht.comp (f:=fun a : ℝ => a^2) (x:=0) hs
  refine ⟨fun a => a*Real.sqrt (g (a^2)),analyticAt_id.mul ha',zero_mul _,?_⟩
  have ht : Tendsto (fun a : ℝ => a^2) (𝓝 0) (𝓝 0) := by simpa using hs.continuousAt.tendsto
  filter_upwards [ht.eventually he,ht.eventually (hg.continuousAt.eventually (lt_mem_nhds hv))]
    with a he' hg'
  simp only [mul_pow,Real.sq_sqrt hg'.le,he',true_and]
  intro h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h]

end Tangential
