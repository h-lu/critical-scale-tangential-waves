module
public import Proofs.Rectangle.Exterior

/-! Exact Jacobian and reflection factors on a central rectangle. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Set Real MeasureTheory PeriodLaw
variable {f U : Field} {V : Line} {k T d : ℝ}

def pull (k : ℝ) (f : Field) : Field := fun x => f (9*x.1,π/k*x.2)
def potential (V : Line) (U : Field) (k : ℝ) : Field :=
  fun x => 2*V (9*x.1)-2*pull k U x

lemma cont_pull (hf : Continuous f) (k : ℝ) : Continuous (pull k f) :=
  hf.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))

lemma cont_potential (hv : Continuous V) (hu : Continuous U) (k : ℝ) :
    Continuous (potential V U k) :=
  (continuous_const.mul (hv.comp (continuous_const.mul continuous_fst))).sub
    (continuous_const.mul (cont_pull hu k))

lemma pull_aff (k : ℝ) (f : Field) : pull k f = stretch (π/k) (affineX f 9 0) := by
  ext p
  simp [pull,stretch_apply,affineX]

lemma smooth_pull (hf : ContDiff ℝ 2 f) (k : ℝ) : ContDiff ℝ 2 (pull k f) :=
  (pull_aff ..).symm ▸ smooth_stretch (smooth_affineX hf 9 0) _

lemma dx_pull (hf : Differentiable ℝ f) (k : ℝ) : dx (pull k f) = (9:ℝ) • pull k (dx f) := by
  rw [pull_aff,dx_stretch,dx_affineX hf,map_smul,pull_aff]

lemma dy_pull (k : ℝ) (f : Field) : dy (pull k f) = (π/k) • pull k (dy f) := by
  rw [pull_aff,dy_stretch,dy_affineX,pull_aff]

lemma dens_even (hv : Function.Even V) (hu : Data.Even U) (hf : Domain V T f) (d : ℝ) :
    Data.Even (dens V U d f) := by
  intro s z
  have h : dx f (-s,z) = -dx f (s,z) := neg_deriv_even (w:=fun x => f (x,z))
    (fun x => (slice_x (hf.smooth.differentiable (by decide)) (x,z)).differentiableAt)
    (fun x => hf.normal x z) s
  have e : dy f (-s,z) = dy f (s,z) := by
    simp only [dy,show (fun t => f (-s,t)) = (fun t => f (s,t)) from
      funext (hf.normal s)]
  simp only [dens,h,e,hv s,hu s z,hf.normal s z,neg_sq]

lemma dens_evenZ (V : Line) (hu : EvenZ U) (hf : Domain V T f) (d : ℝ) :
    EvenZ (dens V U d f) := by
  intro s z
  have e : dx f (s,-z) = dx f (s,z) := by
    simp only [dx,show (fun t => f (t,-z)) = (fun t => f (t,z)) from
      funext fun t => hf.axial t z]
  simp only [dens,e,hf.axial.odd (hf.smooth.differentiable (by decide)),hu s z,hf.axial s z,neg_sq]

lemma even_segment {g : Line} (hg : Continuous g) (he : Function.Even g)
    {a : ℝ} (ha : 0 < a) :
    (∫ s in Icc (-a) a, g s) = 2*a * ∫ x in seg, g (a*x) := by
  rw [seg,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -a ≤ a by linarith),
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left (a:=-1) (b:=1) g ha.ne'
  rw [Certificate.even_half (g:=fun x => g (a*x)) (hg.comp (continuous_const.mul continuous_id))
    (fun x => by simp only [mul_neg,he (a*x)]),mul_neg_one,mul_one,smul_eq_mul] at h
  have hh := congrArg (a * ·) h
  rw [mul_inv_cancel_left₀ ha.ne'] at hh
  linarith only [hh]

lemma swap {s t : Set ℝ} (hs : IsCompact s) (ht : IsCompact t)
    (hf : Continuous f) :
    (∫ x in s, ∫ y in t, f (x,y)) = ∫ y in t, ∫ x in s, f (x,y) := by
  have h := hf.continuousOn.integrableOn_compact (μ:=volume.prod volume) (hs.prod ht)
  unfold IntegrableOn at h
  rw [← Measure.prod_restrict] at h
  exact (integral_prod _ h).symm.trans (integral_prod_symm _ h)

theorem central_integral (hf : Continuous f) (he : Data.Even f) (ha : EvenZ f)
    (hk : 0 < k) :
    (∫ x in central (tau/k), f x) = 36*(π/k)*J (pull k f) := by
  have hi := hf.continuousOn.integrableOn_compact (μ:=volume.prod volume) (central_compact (tau/k))
  have hh : tau/k/2 = π/k := by unfold tau; ring
  have hp : 0 < π/k := by positivity
  refine (setIntegral_prod _ hi).trans ?_
  unfold central at hi
  rw [hh]
  have h₁ (s : ℝ) := even_segment (g:=fun y => f (s,y))
    (hf.comp (continuous_const.prodMk continuous_id)) (ha s) hp
  have h₂ (y : ℝ) := even_segment (g:=fun s => f (s,π/k*y))
    (hf.comp (continuous_id.prodMk continuous_const)) (fun x => he x _) (by norm_num : (0:ℝ)<9)
  have hs : IsCompact seg := isCompact_Icc
  simp_rw [h₁]
  rw [integral_const_mul,swap (f:=fun p => f (p.1,π/k*p.2)) isCompact_Icc hs
    (hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))]
  simp_rw [h₂]
  have hx : J (pull k f) = ∫ x in seg, ∫ y in seg, pull k f (x,y) :=
    setIntegral_prod (μ:=volume) (ν:=volume) (pull k f) (int (cont_pull hf k))
  rw [integral_const_mul,hx,
    swap hs hs (cont_pull hf k)]
  unfold pull
  ring

end Tangential.Rect
