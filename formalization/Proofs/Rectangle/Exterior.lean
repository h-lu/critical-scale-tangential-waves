module
public import Proofs.Rectangle.Localize

/-! Restrict the lower estimate to the central rectangle. The rest
of the physical cylinder has nonnegative density after the shift. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Set Filter MeasureTheory Galerkin PeriodLaw Topology
variable {V : Line} {f U : Field} {k L T d : ℝ}

def central (L : ℝ) := Icc (-9:ℝ) 9 ×ˢ Icc (-(L/2)) (L/2)
def Exterior (V : Line) (U : Field) (d L T : ℝ) := ∀ x ∈ Certificate.middle T,
  x ∉ central L → 0 ≤ 2*V x.1 - 2*U x - d

lemma central_mem (x : Pt) : x ∈ central L ↔ |x.1| ≤ 9 ∧ |x.2| ≤ L/2 :=
  and_congr abs_le.symm abs_le.symm

lemma central_compact (L : ℝ) : IsCompact (central L) := isCompact_Icc.prod isCompact_Icc

lemma cutoff_one {n : ℕ} (hn : 40 ≤ n) (x : ℝ) (hx : |x| ≤ 9) :
    cutoff n x = 1 ∧ deriv (cutoff n) x = 0 := by
  have hh : cutoff n =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |x| < 10 by linarith))] with y hy
    have h₁ : (40:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : |rate n*y| ≤ 1/4 := by
      rw [abs_mul,abs_of_pos (rate_pos n),rate,inv_mul_eq_div,div_le_iff₀ (by positivity)]
      change |y| < 10 at hy
      linarith
    rw [cutoff,patch,ramp_right one_pos (by linarith [(abs_le.mp h₂).1]),
      ramp_left one_pos (abs_le.mp h₂).2,sub_zero]
  exact ⟨hh.eq_of_nhds,hh.deriv_eq.trans (deriv_const ..)⟩

lemma dens_eq (hf : ContDiff ℝ 2 f) {n : ℕ} (hn : 40 ≤ n) (V : Line) (U : Field)
    (d : ℝ) (x : Pt) (hx : |x.1| ≤ 9) :
    dens V U d (localize (cutoff n) f) x = dens V U d f x := by
  have hc := (contDiff_line (cutoff_compact n).1).differentiable (by simp)
  obtain ⟨hv,hd⟩ := cutoff_one hn _ hx
  simp only [dens,localize,dx_mul hc (hf.differentiable (by decide)),
    dy_mul hc (hf.differentiable (by decide)),dx_line,dy_line,Pi.mul_apply,Pi.add_apply,
    Pi.zero_apply,liftLine,hv,hd,one_mul,zero_mul,zero_add]

theorem exterior_bound (hf : Domain V T f) (ht : 0 < T) (hl : L ≤ T)
    (hv : Continuous V) (hu : Continuous U) (hb : BoundedField U) (hp : Period U T)
    (ho : Exterior V U d L T) :
    (∫ p in central L, dens V U d f p) ≤
      pair (some T) f (linearized V U f)-d*N T f^2 := by
  apply ge_of_tendsto (rhs_limit hf hu hb d)
  filter_upwards [eventually_ge_atTop 40] with n hn
  have hs : central L ⊆ Certificate.middle T := fun x hx =>
    ((central_mem x).mp hx).2.trans (by linarith)
  have hm := (central_compact L).measurableSet
  have hc := cutoff_compact n
  have hq : Period (localize (cutoff n) f) T :=
    (show Period (liftLine (cutoff n)) T from rfl).mul hf.period
  have hh := Certificate.middle_int ht
    (per_dens hp V (loc_smooth hc hf.smooth) hq d) (int_loc hc hf.smooth hv hu d T)
  rw [← integral_loc hc hf hv hu ht,← hh.2]
  have hi := (cont_dens hv hu hf.smooth d).continuousOn.integrableOn_compact
    (μ:=volume) (central_compact L)
  have he : (∫ p in central L, dens V U d f p) =
      ∫ p in Certificate.middle T, (central L).indicator (dens V U d f) p := by
    rw [setIntegral_indicator hm,inter_eq_right.mpr hs]
  rw [he]
  refine setIntegral_mono_on (hi.integrable_indicator hm).integrableOn hh.1
    (Certificate.middle_meas _) fun x hx => ?_
  by_cases hx' : x ∈ central L
  · rw [indicator_of_mem hx',dens_eq hf.smooth hn V U d x ((central_mem x).mp hx').1]
  rw [indicator_of_notMem hx',dens]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (ho x hx hx') (sq_nonneg _))

end Tangential.Rect
