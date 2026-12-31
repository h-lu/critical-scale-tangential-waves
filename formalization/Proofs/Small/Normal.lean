module
public import Proofs.Spectral.NormalGap

/-! The one dimensional operator with the actual comparison profile
has a complete classical basis. It need not solve the line equation. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Spectral PeriodLaw Galerkin MeasureTheory
variable {V f : Line} {μ T : ℝ} {j : ℤ}

def mode (T : ℝ) (f : Line) (j : ℤ) := tensor f (Angle.q T j)

lemma mode_smooth (ht : 0 < T) (hf : LineMode (V-X₀) μ f) (j : ℤ) :
    ContDiff ℝ 2 (mode T f j) :=
  (hf.1.comp contDiff_fst).mul (((Angle.test ht j).1.of_le (by simp)).comp contDiff_snd)

lemma mode_period (ht : 0 < T) (f : Line) (j : ℤ) : Period (mode T f j) T :=
  funext fun x => congrArg (f x.1 * ·)
    ((show Function.Periodic _ T from (Angle.test ht j).2) x.2)

lemma mode_mass (hv : IsUpper V) (ht : 0 < T) (hf : LineMode (V-X₀) μ f) (j : ℤ) :
    L2Cell (some T) (mode T f j) :=
  (localized_tensor ht (hf.decay (confines hv)) (Angle.test ht j)).l2

lemma mode_angular (T : ℝ) (f : Line) (j : ℤ) :
    K (mode T f j) = (Angle.freq T j)^2 • mode T f j := by
  ext p
  simp only [K,mode,dy_tensor,Pi.neg_apply,Pi.smul_apply,tensor,Angle.dd,smul_eq_mul]
  ring

lemma mode_eq (hf : LineMode (V-X₀) μ f) (T : ℝ) (j : ℤ) :
    linearized V (liftLine X₀) (mode T f j) =
      (μ+(Angle.freq T j)^2) • mode T f j := by
  ext p
  have hh := congrArg (· * Angle.q T j p.2) (hf.2.2.2 p.1)
  simp only [linearized,A,mode,lap,dx_tensor,dy_tensor,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.mul_apply,Pi.neg_apply,smul_eq_mul,tensor,liftLine,Angle.dd] at hh ⊢
  linarith only [hh]

lemma mode_image (hv : IsUpper V) (ht : 0 < T) (hf : LineMode (V-X₀) μ f) (j : ℤ) :
    L2Cell (some T) (A V (mode T f j)) := by
  have h := mode_mass hv ht hf j
  have hm := (massNorm_mul h (normal_dom hv ht).smooth.continuous
    (fun p => normal_bound p trivial)).1
  rw [sub_eq_iff_eq_add.mp (mode_eq hf T j)]
  exact (h.const_smul _).add (hm.const_smul _)

lemma mode_unit (ht : 0 < T) (hn : (∫ s, f s^2) = 1) (j : ℤ) :
    pair (some T) (mode T f j) (mode T f j) = 1 := by
  rw [mode,pair_tensor,spanZ,Angle.inner ht,ite_eq_left rfl,mul_one]
  simpa only [sq] using hn

lemma parity (hv : IsUpper V) (hf : LineMode (V-X₀) μ f) :
    Function.Even f ∨ Function.Odd f := by
  obtain ⟨c,hc⟩ := (hf.reflect (confines hv)).simple (confines hv) hf
  obtain ⟨s,hs⟩ := hf.exists_nonzero
  have hh : ∀ x, f (-x) = c*f x := fun x => congrFun hc x
  have he := hh (-s)
  rw [neg_neg,hh s,← mul_assoc] at he
  have h : c^2 = 1 := by
    rw [sq]
    exact mul_right_cancel₀ hs (he.symm.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · left; intro x; rw [hh,one_mul]
  right; intro x; rw [hh,neg_one_mul]

lemma mode_axis (hv : IsUpper V) (hf : LineMode (V-X₀) μ f) (he : Function.Even f) :
    Domain V base (mode base f 0) ∧
    linearized V (liftLine X₀) (mode base f 0) = μ • mode base f 0 := by
  refine ⟨⟨mode_smooth base_pos hf _,mode_period base_pos _ _,mode_mass hv base_pos hf _,
    mode_image hv base_pos hf _,fun s z => ?_,fun s z => ?_⟩,?_⟩
  · exact congrArg (· * Angle.q base 0 z) (he s)
  · simp [mode,tensor,Angle.q,Angle.raw,Angle.c,Angle.freq]
  simp [mode_eq hf,Angle.freq]

end Tangential.Small
