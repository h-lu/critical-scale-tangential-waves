module
public import Proofs.Window.Shift

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

lemma weight_ftc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → HasDerivAt f (g t) t) :
    f 0 = (∫ s in Icc (0:ℝ) 1, f s) + ∫ s in Icc (0:ℝ) 1, (s-1)*g s := by
  let F := fun s => (s-1)*f s
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F (f s + (s-1)*g s) s := by
    simpa only [one_mul] using! ((hasDerivAt_id' s).sub_const 1).mul (h _ hs.1)
  have hc : Continuous (fun s => (s-1)*g s) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by unfold F; fun_prop) hd ((hf.add hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_add hf.integrableOn_Icc hc.integrableOn_Icc] at hi
  simpa [F] using hi.symm

def square : Set Pt := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
lemma compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc
def weight (w : Field) (hw : Continuous w) : Window where
  val := square.indicator w
  meas := hw.measurable.indicator compact_square.measurableSet
  supp := HasCompactSupport.of_support_subset_isCompact compact_square
    (support_indicator_subset ..)
  bdd := by
    obtain ⟨B,h⟩ := compact_square.exists_bound_of_continuousOn hw.continuousOn
    refine ⟨max B 0,fun p => ?_⟩
    by_cases hp : p ∈ square
    · rw [indicator_of_mem hp]; exact (h _ hp).trans (le_max_left ..)
    rw [indicator_of_notMem hp,norm_zero]; exact le_max_right .. 

variable (φ : Test D) (u : M)
lemma weighted (w : Field) (hw : Continuous w) :
    (∫ z, φ.val z * (weight w hw).op u z) =
      ∫ s in Icc (0:ℝ) 1, ∫ t in Icc (0:ℝ) 1, w (s,t)*avg φ u (s,t) := by
  rw [show φ.val = (Window.ofTest φ).val from rfl,Window.interchange]
  change (∫ z, square.indicator w z * avg φ u z) = _
  simp_rw [← indicator_mul_left]
  rw [integral_indicator compact_square.measurableSet]
  exact setIntegral_prod _ (μ:=volume) (ν:=volume) (s:=Icc 0 1) (t:=Icc 0 1)
    ((hw.mul (avg_cont φ u)).continuousOn.integrableOn_compact compact_square)

lemma weighted_y {v : M} (h : W opened (0,1) u v) (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ s in Icc (0:ℝ) 1, w s * avg φ u (s,0)) =
      (∫ z, φ.val z * (weight (fun p => w p.1) (hw.comp continuous_fst)).op u z) +
      ∫ z, φ.val z * (weight (fun p => w p.1*(p.2-1))
        ((hw.comp continuous_fst).mul (continuous_snd.sub continuous_const))).op v z := by
  rw [weighted,weighted]
  have he (s : ℝ) : avg φ u (s,0) = (∫ t in Icc (0:ℝ) 1, avg φ u (s,t)) +
      ∫ t in Icc (0:ℝ) 1, (t-1)*avg φ v (s,t) := by
    apply weight_ftc (f:=fun t => avg φ u (s,t)) (g:=fun t => avg φ v (s,t))
      ((avg_cont ..).comp (continuous_const.prodMk continuous_id))
      ((avg_cont ..).comp (continuous_const.prodMk continuous_id))
    intro t ht
    exact avg_weak φ h (γ:=fun r => (s,r))
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) ht.le
  have hi (f : Field) (hf : Continuous f) (a : M) :
      IntegrableOn (fun s => ∫ t in Icc (0:ℝ) 1, f (s,t)*avg φ a (s,t)) (Icc (0:ℝ) 1) := by
    have hh : Integrable (fun z => f z * avg φ a z)
        ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hf.mul (avg_cont ..)).continuousOn.integrableOn_compact compact_square
    exact hh.integral_prod_left
  rw [← integral_add (hi (fun p => w p.1) (hw.comp continuous_fst) u)
    (hi (fun p => w p.1*(p.2-1)) ((hw.comp continuous_fst).mul
      (continuous_snd.sub continuous_const)) v)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  dsimp only
  rw [he,mul_add]
  simp only [mul_assoc,integral_const_mul]

end Tangential.Wall.Flat
