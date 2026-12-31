module
public import Proofs.Chart.Power

/-! Realization of untruncated coefficient sums in the physical
mass space. No differentiability across a sharp cutoff is required
for the individual source terms. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Real Finset MeasureTheory Set Galerkin Tangential.Small
variable {f X Y : Field} {x : Space}

lemma mass (hf : Continuous f) : L2Cell (some tau) (physical 1 f) := by
  let S := Icc (-9:ℝ) 9 ×ˢ Icc (0:ℝ) tau
  let g : Field := fun p => f (p.1/9,p.2)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous g := hf.comp ((continuous_fst.div_const _).prodMk continuous_snd)
  have hm : MemLp g 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((show Continuous (fun x => g x^2) from hc.pow 2).continuousOn.integrableOn_compact hs)
  have hi : MemLp (S.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).mpr hm
  apply (hi.restrict _).ae_eq
  filter_upwards [ae_restrict_mem (region_meas (some tau))] with p hp
  rw [physical_apply,one_mul]
  split
  next h => exact indicator_of_mem (show p ∈ S from ⟨abs_le.mp h,hp.1.le,hp.2.le⟩) _
  next h => exact indicator_of_notMem (show p ∉ S from fun he => h (abs_le.mpr he.1)) _

def place (hf : Continuous f) : Space := (mass hf).toLp _
lemma placed (hf : Continuous f) : Rep (place hf) (physical 1 f) := (mass hf).coeFn_toLp

lemma place_sq (hf : Continuous f) (he : Tangential.Data.Even f) :
    ‖place hf‖^2 = 18*tau*avg (fun p => f p^2) := by
  rw [(placed hf).norm,norm_sq hf he zero_lt_one (one_mul _) (mass hf)]

lemma place_upper (hf : Continuous f) (he : Tangential.Data.Even f) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ p ∈ box, |f p| ≤ A) : ‖place hf‖ ≤ 11*A := by
  apply le_of_sq_le_sq _ (by positivity)
  have hi := avg_le (f:=fun p => f p^2) (g:=fun _ => A^2) (hf.pow 2) continuous_const
    (fun p hp => sq_le_sq.mpr ((hb p hp).trans (le_abs_self _)))
  rw [avg_line (f:=fun _ => A^2) continuous_const] at hi
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hi
  have hp := tau_pos
  rw [place_sq hf he]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    ((mul_le_mul_of_nonneg_right tau_bounds.2 (sq_nonneg A)).trans
      (by linarith only [sq_nonneg A]))

lemma rep_series {F : ℕ → Field} {a : ℕ → Space} {n : ℕ}
    (h : ∀ i, Rep (a i) (physical 1 (F i))) (t : ℝ) :
    Rep (series n a t) (physical 1 (fun p => series n (fun i => F i p) t)) := by
  induction n with
  | zero =>
    rw [show physical 1 (fun p => series 0 (fun i => F i p) t) = 0 by
      ext p; simp [physical_apply,series]]
    simpa only [series,range_zero,sum_empty] using (Rep.zero : Rep (0:Space) 0)
  | succ n ih =>
    have hh := ih.add ((h n).smul (r t^n))
    rw [series,sum_range_succ]
    convert hh using 1
    · rfl
    ext p
    simp only [physical_apply,series,sum_range_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp

lemma angular_cut (h : CutModes f X Y) {V : Line} (hv : IsUpper V) :
    Angular (physical 1 f) := by
  have hd := h.dom hv (one_mul tau)
  refine ⟨hd.smooth,hd.period,hd.mass,slab_mem (diff_dy hd.smooth).continuous ?_ _,
    slab_mem (cont_ddy hd.smooth) ?_ _⟩
  · exact fun p hp => traceX (fun q hq => physical_zero _ _ q (hq.symm ▸ hp)) p rfl
  intro p hp
  rw [h.yy_phys,Pi.smul_apply,physical_zero _ _ p hp,smul_zero]

lemma k_cut (h : CutModes f X Y) : K (physical 1 f) = physical 1 Y := by
  rw [K,h.yy_phys]; simp

end Tangential.Certificate.Chart
