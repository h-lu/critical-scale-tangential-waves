module
public import Proofs.Layer.Track

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Model
variable {ι : Type*} (b : Model ι) {R T : ℝ} {f : Line}

lemma periodic_coeff (n : ℕ) (hs : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f T) (hT : 0 < T)
    {c : ι → Line} {L : ℝ} (hL : 0 < L) (hc : ∀ i r, |r| < R → |c i r| ≤ L) :
    b.Track R n (fun i r => c i r • f) := by
  induction n generalizing f c with
  | zero =>
    have hk : IsCompact (range f) := by
      rw [← hp.image_Icc hT 0]
      exact isCompact_Icc.image hs.continuous
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
    refine ⟨fun i r => hs.const_smul (c i r),L*(|B|+1),by positivity,Eventually.of_forall
      (fun t i hi r hr y => ?_)⟩
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    have he : |f y| ≤ B := hB _ (mem_range_self _)
    exact mul_le_mul (hc _ _ hr) (he.trans (by linarith [le_abs_self B])) (abs_nonneg _) hL.le
  | succ n ih =>
    have he : b.D (fun i r => c i r • f) = fun i r => (b.h i*c i r) • deriv f := by
      funext i r t
      simp only [D,Pi.smul_apply,deriv_const_smul _ (hs.differentiable (by simp) t),
        smul_eq_mul,mul_assoc]
    refine ⟨ih hs hp hc,?_⟩
    rw [he]
    apply ih (contDiff_infty_iff_deriv.mp hs).2 hp.deriv
    intro i r hr
    rw [abs_mul,abs_of_pos (b.pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b.one _)).trans (hc _ _ hr)

variable {b} {F : Lines ι} {n : ℕ}

lemma Track.last (h : b.Track R n F) :
    b.Control R (fun i r => b.h i ^ n • iteratedDeriv n (F i r)) := by
  induction n generalizing F with
  | zero => simpa only [pow_zero,one_smul,iteratedDeriv_zero] using h.base
  | succ n ih =>
    have he : (fun i r => b.h i ^ (n+1) • iteratedDeriv (n+1) (F i r)) =
        fun i r => b.h i ^ n • iteratedDeriv n (b.D F i r) := by
      funext i r y
      have hs := (contDiff_infty_iff_deriv.mp (h.base.1 i r)).2
      simp only [D,Pi.smul_apply,iteratedDeriv_const_smul
        (contDiff_infty.mp hs n).contDiffAt,iteratedDeriv_succ',pow_succ,smul_smul]
    rw [he]
    exact ih h.2

lemma Track.le {m : ℕ} (h : b.Track R n F) (he : m ≤ n) : b.Track R m F := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih h.1

end Model

end Tangential.Wall.Layer
