module
public import Proofs.Floquet.Energy

/-! The two components of the Green current for a weak jet and
a twice continuously differentiable twisted function. -/
public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped ContDiff
variable {T β : ℝ} {f : CJet} {v : CField}

lemma re_cDx (h : Differentiable ℝ v) : Complex.re ∘ cDx v = dx (Complex.re ∘ v) :=
  congrArg (fun j : Jet => j.2.1) (re_cjet h)
lemma im_cDx (h : Differentiable ℝ v) : Complex.im ∘ cDx v = dx (Complex.im ∘ v) :=
  congrArg (fun j : Jet => j.2.1) (im_cjet h)

lemma reg_cDx {n m : ℕ∞ω} (h : ContDiff ℝ n v) (hn : m+1 ≤ n) : ContDiff ℝ m (cDx v) := by
  have hd := h.differentiable (ne_of_gt (lt_of_lt_of_le (show 0 < m+1 by simp) hn))
  have hr : ContDiff ℝ n (Complex.re ∘ v) := Complex.reCLM.contDiff.comp h
  have hi : ContDiff ℝ n (Complex.im ∘ v) := Complex.imCLM.contDiff.comp h
  rw [← join_eq (cDx v),re_cDx hd,im_cDx hd]
  exact join_reg (contDiff_dx hr hn) (contDiff_dx hi hn)

lemma partial_x (h : ContDiff ℝ 1 v) :
    Partial (1,0) (Complex.re ∘ v) (Complex.re ∘ cDx v) ∧
      Partial (1,0) (Complex.im ∘ v) (Complex.im ∘ cDx v) := by
  rw [re_cDx (h.differentiable one_ne_zero),im_cDx (h.differentiable one_ne_zero)]
  exact ⟨partial_x_classical (Complex.reCLM.contDiff.comp h),
    partial_x_classical (Complex.imCLM.contDiff.comp h)⟩

lemma flux_x (hf : TwistDomain T β f) (hv : ContDiff ℝ 2 v) :
    Partial (1,0) (dot f.1 (cDx v)) (dot f.2.1 (cDx v) + dot f.1 (cDx (cDx v))) := by
  have hd := reg_cDx (m:=1) hv (by decide)
  exact div_mul hf.1 hf.2.1 hf.2.2.1 hf.l2 hf.x (weak_jet_iff.mp hf.real.1).1
    (weak_jet_iff.mp hf.imag.1).1 hd.continuous (reg_cDx (m:=0) hd (by decide)).continuous
    (partial_x hd).1 (partial_x hd).2

lemma re_cdy (h : Differentiable ℝ v) : Complex.re ∘ cdy v = dy (Complex.re ∘ v) :=
  congrArg (fun j : Jet => j.2.2) (re_cjet h)
lemma im_cdy (h : Differentiable ℝ v) : Complex.im ∘ cdy v = dy (Complex.im ∘ v) :=
  congrArg (fun j : Jet => j.2.2) (im_cjet h)

lemma reg_cdy {n m : ℕ∞ω} (h : ContDiff ℝ n v) (hn : m+1 ≤ n) : ContDiff ℝ m (cdy v) := by
  have hd := h.differentiable (ne_of_gt (lt_of_lt_of_le (show 0 < m+1 by simp) hn))
  have hr : ContDiff ℝ n (Complex.re ∘ v) := Complex.reCLM.contDiff.comp h
  have hi : ContDiff ℝ n (Complex.im ∘ v) := Complex.imCLM.contDiff.comp h
  rw [← join_eq (cdy v),re_cdy hd,im_cdy hd]
  exact join_reg (contDiff_dy hr hn) (contDiff_dy hi hn)

lemma partial_y (h : ContDiff ℝ 1 v) :
    Partial (0,1) (Complex.re ∘ v) (Complex.re ∘ cdy v) ∧
      Partial (0,1) (Complex.im ∘ v) (Complex.im ∘ cdy v) := by
  rw [re_cdy (h.differentiable one_ne_zero),im_cdy (h.differentiable one_ne_zero)]
  exact ⟨partial_y_classical (Complex.reCLM.contDiff.comp h),
    partial_y_classical (Complex.imCLM.contDiff.comp h)⟩

lemma flux_y (hf : TwistDomain T β f) (hv : ContDiff ℝ 2 v) :
    Partial (0,1) (dot f.1 (cdy v)) (dot f.2.2 (cdy v) + dot f.1 (cdy (cdy v))) := by
  have hd := reg_cdy (m:=1) hv (by decide)
  exact div_mul hf.1 hf.2.1 hf.2.2.2.1 hf.l2 hf.y (weak_jet_iff.mp hf.real.1).2
    (weak_jet_iff.mp hf.imag.1).2 hd.continuous (reg_cdy (m:=0) hd (by decide)).continuous
    (partial_y hd).1 (partial_y hd).2

end Tangential.Floquet
