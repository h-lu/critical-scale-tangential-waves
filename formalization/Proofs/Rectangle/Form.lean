module
public import Proofs.Traces.Measure

/-! Area and kinetic pairings on the unit square. The map to physical
coordinates is (x,y) ↦ (9x,π y/k). -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Set Real MeasureTheory Finset

def seg := Icc (0:ℝ) 1
def sqr := seg ×ˢ seg
def J (f : Field) := ∫ p in sqr, f p
def M (f g : Field) := J (f*g)
def K (k : ℝ) (f g : Field) := M (dx f) (dx g)/81 + (k/π)^2 * M (dy f) (dy g)

variable {f g h r : Field} {k a : ℝ} {ι : Type*}

lemma compact : IsCompact sqr := isCompact_Icc.prod isCompact_Icc
lemma meas : MeasurableSet sqr := compact.measurableSet
lemma int (h : Continuous f) : IntegrableOn f sqr := h.continuousOn.integrableOn_compact compact

lemma J_const (a : ℝ) : J (fun _ => a) = a := by
  have hh := int (f:=fun _ => a) continuous_const
  have h := setIntegral_prod (μ:=volume) (ν:=volume) (fun _ : Pt => a) (s:=seg) (t:=seg) hh
  refine h.trans ?_
  simp [seg]

lemma J_add (hf : Continuous f) (hg : Continuous g) : J (f+g) = J f + J g :=
  integral_add' (int hf) (int hg)

lemma J_smul (a : ℝ) (f : Field) : J (a • f) = a*J f := by
  simp [J,integral_const_mul]

lemma J_le (hf : Continuous f) (hg : Continuous g) (h : ∀ p ∈ sqr, f p ≤ g p) :
    J f ≤ J g := setIntegral_mono_on (int hf) (int hg) meas h

lemma M_pos (f : Field) : 0 ≤ M f f := integral_nonneg fun _ => mul_self_nonneg _

lemma M_sym (f g : Field) : M f g = M g f := by rw [M,mul_comm,M]

@[simp] lemma M_zero (f : Field) : M 0 f = 0 := by simp [M,J]

lemma M_add (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    M (f+g) h = M f h + M g h := by
  rw [M,add_mul,J_add (hf.mul hh) (hg.mul hh)]
  rfl

lemma M_sub (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    M (f-g) h = M f h - M g h := by
  simp only [M,J,Pi.mul_apply,Pi.sub_apply,sub_mul]
  exact integral_sub (int (hf.mul hh)) (int (hg.mul hh))

lemma M_smul (a : ℝ) (f g : Field) : M (a • f) g = a*M f g := by
  rw [M,smul_mul_assoc,J_smul,M]

lemma M_mul (f g h : Field) : M (f*g) h = M g (f*h) := by
  rw [M,M,mul_comm f,mul_assoc]

lemma M_sum (s : Finset ι) {F : ι → Field} (hF : ∀ i ∈ s, Continuous (F i)) (hg : Continuous g) :
    M (∑ i ∈ s, F i) g = ∑ i ∈ s, M (F i) g := by
  simp only [M,J,Pi.mul_apply,Finset.sum_apply,sum_mul]
  exact integral_finsetSum _ (fun i hi => int ((hF i hi).mul hg))

lemma M_sq (hf : Continuous f) (hg : Continuous g) :
    M (f+g) (f+g) = M f f + 2*M f g + M g g := by
  rw [M_add hf hg (hf.add hg),M_sym f,M_sym g (f+g),
    M_add hf hg hf,M_add hf hg hg,M_sym g f]
  ring

lemma M_diff (hf : Continuous f) (hg : Continuous g) :
    M (f-g) (f-g) = M f f - 2*M f g + M g g := by
  rw [M_sub hf hg (hf.sub hg),M_sym f,M_sym g (f-g),
    M_sub hf hg hf,M_sub hf hg hg,M_sym g f]
  ring

lemma K_pos (k : ℝ) (f : Field) : 0 ≤ K k f f :=
  add_nonneg (div_nonneg (M_pos _) (by norm_num)) (mul_nonneg (sq_nonneg _) (M_pos _))

lemma K_sym (k : ℝ) (f g : Field) : K k f g = K k g f := by
  rw [K,K,M_sym (dx f),M_sym (dy f)]

lemma K_smul (k a : ℝ) (f g : Field) : K k (a • f) g = a * K k f g := by
  rw [K,K,dx_smul,dy_smul,M_smul,M_smul]
  ring

lemma K_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    K k (f+g) h = K k f h + K k g h := by
  rw [K,K,K,dx_add (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    dy_add (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    M_add (diff_dx hf).continuous (diff_dx hg).continuous (diff_dx hh).continuous,
    M_add (diff_dy hf).continuous (diff_dy hg).continuous (diff_dy hh).continuous]
  ring

lemma K_sq (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    K k (f+g) (f+g) = K k f f + 2*K k f g + K k g g := by
  rw [K_add hf hg (h:=f+g) (hf.add hg),K_sym k f,K_sym k g (f+g),
    K_add hf hg hf,K_add hf hg hg,K_sym k g f]
  ring

lemma K_diff (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    K k (f-g) (f-g) = K k f f - 2*K k f g + K k g g := by
  rw [K,K,K,K,dx_sub (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    dy_sub (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    M_diff (diff_dx hf).continuous (diff_dx hg).continuous,
    M_diff (diff_dy hf).continuous (diff_dy hg).continuous]
  ring

end Tangential.Rect
