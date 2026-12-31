module
public import Proofs.GrowingPoint.Integral

/-! The prescribed moving-window norm bounds each smooth localized L² test uniformly in its centre. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest

structure Bump (p : Line) : Prop where
  compact : compactLine p
  off : ∀ x, 1 ≤ |x| → p =ᶠ[𝓝 x] 0

def window (p : Line) (t : ℝ) : Field := transverse (fun z => p (z-t))
def loc (p : Line) (f : Field) (t : ℝ) := window p t * f

def Bound (ν : ℝ) (f : Field) := ∀ p, Bump p → IntegralBound ν (square (loc p f))

variable {ν : ℝ} {p : Line} {f : Field}

lemma Bump.der (h : Bump p) : Bump (deriv p) := by
  refine ⟨h.compact.der,fun x hx => ?_⟩
  have he := (h.off x hx).deriv
  simpa only [deriv_zero] using he

lemma bump : Bump (patch (1/2)) ∧ patch (1/2) 0 = 1 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  refine ⟨⟨⟨patch_reg _,patch_compact hp⟩,fun x hx => patch_zero hp ?_⟩,?_⟩
  · intro hh
    exact (not_lt_of_ge hx) (abs_lt.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)
  rw [patch,ramp_right hp (by norm_num),ramp_left hp (by norm_num),sub_zero]

lemma Bump.smooth (h : Bump p) (t : ℝ) : ContDiff ℝ ∞ (window p t) :=
  h.compact.1.comp (contDiff_snd.sub contDiff_const)

lemma Bump.x (_h : Bump p) (t : ℝ) : dx (window p t) = 0 := dx_transverse _

lemma Bump.y (h : Bump p) (t : ℝ) : dy (window p t) = window (deriv p) t := by
  rw [window,dy_transverse]
  have he : deriv (fun z => p (z-t)) = fun z => deriv p (z-t) := by
    ext z
    have hd := ((h.compact.1.differentiable (by simp) (z-t)).hasDerivAt.comp z
      ((hasDerivAt_id' z).sub_const t)).deriv
    rw [mul_one] at hd
    exact hd
  rw [he]; rfl

lemma Bump.lap (h : Bump p) (t : ℝ) :
    Tangential.lap (window p t) = window (deriv (deriv p)) t := by
  rw [Tangential.lap,h.x,h.y,h.der.y,dx_zero,zero_add]

lemma restricted (hf : OnStrips f) (t : ℝ) :
    MemLp f 2 (volume.restrict (slabAt t)) := by
  refine (hf (|t|+1) (by positivity)).mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro x hx
  change |x.2| < _
  have ht : |x.2-t| < 1 := hx
  linarith only [ht,abs_sub_abs_le_abs_sub x.2 t]

lemma bound (hd : Continuous f) (hf : OnStrips f) (hw : Controlled f (fun t => ν*|t|)) : Bound ν f := by
  intro p hp
  obtain ⟨C,hC,hb⟩ := hw
  obtain ⟨B,hB⟩ := hp.compact.2.exists_bound_of_continuous hp.compact.1.continuous
  let K := |B|+1
  have hk : 0 < K := by unfold K; positivity
  have hm (t) : MeasurableSet (slabAt t) :=
    measurableSet_lt (continuous_snd.sub continuous_const).abs.measurable measurable_const
  have hi (t) : Integrable ((slabAt t).indicator (fun x => K^2*f x^2)) :=
    IntegrableOn.integrable_indicator ((restricted hf t).integrable_sq.const_mul _) (hm t)
  have ht : IntegralBound ν (fun t => (slabAt t).indicator (fun x => K^2*f x^2)) := by
    refine ⟨hi,K^2*C^2,by positivity,fun t => ?_⟩
    rw [integral_indicator (hm t),integral_const_mul,mul_assoc,← mul_pow]
    have he := pow_le_pow_left₀ (show 0 ≤ localN f t from sqrt_nonneg _) (hb t) 2
    rw [localN,l2Norm,sq_sqrt (show 0 ≤ sqMass _ _ from integral_nonneg fun _ => sq_nonneg _)] at he
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hc : ∀ t, Continuous (loc p f t) → Continuous (square (loc p f) t) :=
    fun _ h => h.pow 2
  refine ht.lower (fun t => hc t ((hp.smooth t).continuous.mul hd)) (fun _ _ => sq_nonneg _)
    (fun t x => ?_)
  by_cases hx : x ∈ slabAt t
  · rw [indicator_of_mem hx,square,loc,Pi.mul_apply,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hB (x.2-t)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))) 2
  have hh := (hp.off (x.2-t) (le_of_not_gt hx)).self_of_nhds
  simp only [square,loc,window,transverse,Pi.mul_apply,hh,Pi.zero_apply,zero_mul,
    indicator_of_notMem hx,zero_pow (by decide : (2:ℕ) ≠ 0),le_refl]

end Tangential.GrowingPoint

