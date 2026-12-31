module
public import Proofs.Traces.Strip

/-! Exact Jacobian for the physical norm, with both sides of the
normal axis and a complete tangential period. -/
public noncomputable section
namespace Tangential.Certificate
open Galerkin Real Set MeasureTheory
variable {f : Field} {k T : ℝ}

lemma open_interval (a : ℝ) (ha : 0 ≤ a) (g : Line) :
    (∫ x in Ioo (0:ℝ) a, g x) = ∫ x in (0:ℝ)..a, g x := by
  rw [intervalIntegral.integral_of_le ha,Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma avg_swap (hf : Continuous f) :
    avg f = (∫ z in (0:ℝ)..tau, ∫ x in (0:ℝ)..1, f (x,z))/tau := by
  have hi := box_int hf
  unfold avg box
  change (∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) tau, f p
    ∂(volume.prod volume))/tau = _
  unfold IntegrableOn box at hi
  change Integrable f ((volume.prod volume).restrict _) at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm _ hi,open_interval _ (by unfold tau; positivity)]
  simp_rw [open_interval _ zero_le_one]

lemma even_half {g : Line} (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    (∫ x in (-1:ℝ)..1, g x) = 2 * ∫ x in (0:ℝ)..1, g x := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=1) g
  simp only [he,neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
    (hg.intervalIntegrable ..),← h,two_mul]

lemma normal_int (hf : Continuous f) (he : Data.Even f) (k z : ℝ) :
    (∫ s : ℝ, physical k f (s,z)) = 18 * ∫ x in (0:ℝ)..1, f (x,k*z) := by
  have hh : ∀ s ∉ Icc (-9:ℝ) 9, physical k f (s,z) = 0 :=
    fun _ hs => physical_zero _ _ _ (lt_of_not_ge fun h => hs (abs_le.mp h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  have eq : (∫ s in Icc (-9:ℝ) 9, physical k f (s,z)) =
      (∫ s in Icc (-9:ℝ) 9, f (s/9,k*z)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact (physical_apply ..).trans (ite_eq_left (abs_le.mpr hs))
  rw [eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-9:ℝ) ≤ 9),
    intervalIntegral.integral_comp_div (fun x => f (x,k*z)) (by norm_num : (9:ℝ) ≠ 0),
    smul_eq_mul,neg_div,div_self (by norm_num : (9:ℝ) ≠ 0),
    even_half (g:=fun x => f (x,k*z)) (hf.comp (continuous_id.prodMk continuous_const))
      (fun x => he x _)]
  ring

theorem physical_int (hf : Continuous f) (he : Data.Even f) (hk : 0 < k) (ht : k*T = tau)
    (hi : IntegrableOn (physical k f) (region (some T))) :
    (∫ p in region (some T), physical k f p) = 18*T * avg f := by
  have htau : 0 < tau := by unfold tau; positivity
  have hp : 0 < T := pos_of_mul_pos_right (ht.symm ▸ htau : 0 < k*T) hk.le
  unfold IntegrableOn at hi
  rw [measure_region] at hi ⊢
  rw [integral_prod_symm _ hi,spanZ,open_interval _ hp.le,avg_swap hf]
  simp_rw [normal_int hf he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun z => ∫ x in (0:ℝ)..1, f (x,z)) hk.ne',smul_eq_mul,mul_zero,ht]
  field_simp
  ring_nf
  rw [mul_assoc,ht]

lemma norm_sq (hf : Continuous f) (he : Data.Even f) (hk : 0 < k) (ht : k*T = tau)
    (hi : L2Cell (some T) (physical k f)) :
    N T (physical k f)^2 = 18*T*avg (fun x => f x^2) := by
  have eq : (fun p => physical k f p^2) = physical k (fun p => f p^2) := by
    ext p
    rw [physical_apply,physical_apply]
    split <;> simp
  have hh := hi.integrable_sq
  change IntegrableOn (fun p => physical k f p^2) (region (some T)) at hh
  rw [eq] at hh
  rw [N,massNorm_sq,pair_self,sqMass,eq]
  exact physical_int (hf.pow _) (fun s z => congrArg (·^2) (he s z)) hk ht hh

end Tangential.Certificate
