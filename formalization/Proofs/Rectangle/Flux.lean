module
public import Proofs.Rectangle.Matrix
public import Proofs.Traces.FinalCell

/-! Localization without an extra form-domain hypothesis. Square the
cutoff on the operator side and keep the exact derivative error. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Galerkin PeriodLaw Set MeasureTheory Filter Topology
variable {f g U : Field} {V p : Line} {T d : ℝ}

def dens (V : Line) (U : Field) (d : ℝ) (f : Field) : Field :=
  fun x => dx f x^2+dy f x^2+(2*V x.1 - 2*U x - d)*f x^2
def src (V : Line) (U : Field) (d : ℝ) (f : Field) : Field :=
  fun x => f x*linearized V U f x - d*f x^2

def localize (p : Line) (f : Field) := liftLine p * f
def flux (p : Line) (f g : Field) := localize p (localize p f * g)
def rhs (p : Line) (V : Line) (U : Field) (d : ℝ) (f : Field) :=
  fun x : Pt => src V U d f x * p x.1 ^ 2 + f x^2 * deriv p x.1 ^ 2

lemma cont_dens (hv : Continuous V) (hu : Continuous U) (hf : ContDiff ℝ 2 f) (d : ℝ) :
    Continuous (dens V U d f) :=
  (((diff_dx hf).continuous.pow 2).add ((diff_dy hf).continuous.pow 2)).add
    ((((continuous_const.mul (hv.comp continuous_fst)).sub (continuous_const.mul hu)).sub
      continuous_const).mul (hf.continuous.pow 2))

lemma per_dens (hu : Period U T) (V : Line) (hf : ContDiff ℝ 2 f) (hp : Period f T) (d : ℝ) :
    Period (dens V U d f) T := by
  ext x
  change _ + (2*V x.1-2*shift U T x-d)*shift f T x^2 = _
  change (shift (dx f) T x)^2+(shift (dy f) T x)^2+_ = _
  rw [show shift (dx f) T = _ from hp.dx,show shift (dy f) T = _ from
    hp.dy (hf.differentiable (by decide)),show shift f T = f from hp,show shift U T = U from hu]
  rfl

lemma int_X (hc : Continuous f) (hp : compactLine p)
    (hz : ∀ x : Pt, x.1 ∉ tsupport p → f x = 0) (T : ℝ) :
    IntegrableOn f (region (some T)) := by
  let S := tsupport p ×ˢ Icc 0 T
  have hs : IsCompact S := hp.2.prod isCompact_Icc
  refine ((hc.continuousOn.integrableOn_compact (μ:=volume) hs).integrable_indicator
    hs.measurableSet).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (region_meas (some T))] with x hx
  by_cases h : x ∈ S
  · exact indicator_of_mem h _
  exact (indicator_of_notMem h f).trans (hz x (fun he => h ⟨he,hx.1.le,hx.2.le⟩)).symm

lemma flux_zero (p : Line) (f g : Field) (x : Pt) (hx : x.1 ∉ tsupport p) :
    flux p f g x = 0 := by simp [flux,localize,liftLine,image_eq_zero_of_notMem_tsupport hx]

lemma dx0 (hz : ∀ x : Pt, x.1 ∉ tsupport p → f x = 0) (x : Pt) (hx : x.1 ∉ tsupport p) :
    dx f x = 0 := by
  have hh : (fun t => f (t,x.2)) =ᶠ[𝓝 x.1] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds hx] with y hy
    exact hz (y,x.2) hy
  exact hh.deriv_eq.trans (deriv_const ..)

lemma dy0 (hz : ∀ x : Pt, x.1 ∉ tsupport p → f x = 0) (x : Pt) (hx : x.1 ∉ tsupport p) :
    dy f x = 0 := by
  rw [dy,show (fun t => f (x.1,t)) = fun _ => 0 from funext fun y => hz (x.1,y) hx]
  simp

lemma flux_c (hp : compactLine p) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (flux p f g) := by
  have hh : ContDiff ℝ 1 (liftLine p) := contDiff_line (hp.1.of_le (by simp))
  exact hh.mul ((hh.mul (hf.of_le (by decide))).mul hg)

lemma flux_eq (hp : compactLine p) (hf : ContDiff ℝ 2 f) (V : Line) (U : Field) (d : ℝ) :
    dens V U d (localize p f) = rhs p V U d f +
      dx (flux p f (dx f)) + dy (flux p f (dy f)) := by
  have hh : Differentiable ℝ (liftLine p) := (contDiff_line hp.1).differentiable (by simp)
  have ht := hf.differentiable (by decide)
  have hl := hh.mul ht
  ext x
  simp only [dens,localize,flux,rhs,src,linearized,A,lap,
    dx_mul hh (hl.mul (diff_dx hf)),dy_mul hh (hl.mul (diff_dy hf)),
    dx_mul hl (diff_dx hf),dy_mul hl (diff_dy hf),dx_mul hh ht,dy_mul hh ht,dx_line,dy_line,
    Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
    liftLine]
  ring

end Tangential.Rect
