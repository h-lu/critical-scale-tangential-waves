module
public import Proofs.Band.Normalize

/-! The error relative to translation has a known jump in its
derivative and an interior source equal to minus the level times the mode. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist
open scoped ContDiff
variable {c : Cells} {T β a B D ε : ℝ} {W : Field} {v u : CField}

def defect (W : Field) (v : CField) := v - realField (dy W)

lemma cdy_sub (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    cdy (u-v) = cdy u - cdy v :=
  funext fun p => deriv_sub (c_slice_y hu p) (c_slice_y hv p)

lemma cdy_real {f : Field} (h : Differentiable ℝ f) : cdy (realField f) = realField (dy f) :=
  funext fun p => (slice_y h p).ofReal_comp.deriv

lemma trans_eq (hc : c.Lines) (hw : Wave c.upper W T) :
    TwistEquation T 0 (c.U W) 0 (realField (dy W)) :=
  translation hc hw ⟨0,by simp⟩

lemma err_sub (hc : c.Lines) (hw : Wave c.upper W T)
    (h : TwistEquation T β (c.U W) a v) (z : ℂ) :
    err c W (Complex.re ∘ (z • defect W v)) = err c W (Complex.re ∘ (z • v)) := by
  let u := realField (dy W)
  have he := trans_eq hc hw
  have hr := cont_re (h.smul z).1
  have hs : ContDiff ℝ 2 (Complex.re ∘ (z • u)) := cont_re (he.smul z).1
  have hm : Complex.re ∘ (z • defect W v) = (Complex.re ∘ (z • v))-(Complex.re ∘ (z • u)) := by
    ext p
    simp [defect,u,smul_sub]
  ext p
  rw [hm]
  have h0 := real_eq he z p
  change err c W (Complex.re ∘ (z • u)) p = _ at h0
  simp only [err,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    lap_sub hr.contDiffAt hs.contDiffAt] at h0 ⊢
  linarith only [h0]

namespace Mode
variable (h : Mode c T β a W v)
include h

lemma rapid (hc : c.Lines) : RapidField v := rapid_mode hc h.wave h.eq

lemma rapid_defect (hc : c.Lines) : RapidField (defect W v) := by
  simpa only [defect,neg_one_smul,sub_eq_add_neg] using
    (h.rapid hc).add ((rapid_mode hc h.wave (trans_eq hc h.wave)).smul (-1))

lemma seam (s : ℝ) : defect W v (s,T/2) = multiplier β * defect W v (s,-(T/2)) := by
  have hp := h.wave.2.2.2.1.odd (h.wave.1.1.1.differentiable (by decide)) s (T/2)
  simp only [defect,Pi.sub_apply,realField,hp,h.wave.dy_half,end_eq h.eq.2.1,neg_zero,
    Complex.ofReal_zero,sub_zero]

lemma boundary_value (s : ℝ) : defect W v (s,T/2) = v (s,T/2) := by
  simp [defect,realField,h.wave.dy_half]

lemma jump (s : ℝ) :
    cdy (defect W v) (s,T/2) - multiplier β * cdy (defect W v) (s,-(T/2)) =
      -gap β * dy (dy W) (s,T/2) := by
  have hd := h.wave.1.1.1.differentiable (by decide)
  have hr := diff_dy h.wave.1.1.1
  have hp : dy (dy W) (s,T/2) = dy (dy W) (s,-(T/2)) := by
    simpa only [shift,show -(T/2)+T=T/2 by ring] using
      congrFun ((h.wave.2.2.1.dy hd).dy hr) (s,-(T/2))
  rw [defect,cdy_sub (h.eq.1.differentiable (by decide))
    (show Differentiable ℝ (realField (dy W)) from Complex.ofRealCLM.differentiable.comp hr),
    cdy_real hr]
  simp only [Pi.sub_apply,realField,end_eq h.eq.2.2.1,hp,gap]
  ring

lemma pinned (hc : c.Lines) (hv : size T v B) (hd : ∀ s, |dy (dy W) (s,T/2)| ≤ D) :
    Pinned c T (|a| * B + ‖gap β‖*D) W (multiplier β) (defect W v) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans
    (hv (0,0) (by change |(0:ℝ)| ≤ _; rw [abs_zero]; exact (half_pos h.wave.2.1).le))
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  refine ⟨h.wave,unit_mul _,h.rapid_defect hc,by simp [defect,h.value,realField],h.seam,?_,?_⟩
  · intro s
    rw [h.jump,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hd s) (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  intro z
  rw [err_sub hc h.wave h.eq]
  exact fun p hp => (source_bound h.eq hv z p hp).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))

lemma mode (ht : 2 < T) : TwistMode T β (c.U W) a v := by
  refine ⟨h.eq,fun he => ?_⟩
  have hv := h.value
  rw [he,Pi.zero_apply] at hv
  exact (h.wave.2.2.2.2 0 1 ⟨one_pos,by linarith⟩).ne
    (Complex.ofReal_eq_zero.mp hv.symm)

end Mode
end Tangential.Band
