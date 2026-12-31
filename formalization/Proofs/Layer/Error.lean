module
public import Proofs.Layer.Restriction

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {ι : Type*}

lemma sign_abs (t : ℝ) : Real.sign t*t = |t| := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [Real.sign_of_neg h,abs_of_neg h,neg_one_mul]
  · simp [h]
  rw [Real.sign_of_pos h,abs_of_pos h,one_mul]

lemma sign_bd (t : ℝ) : |-Real.sign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with h|h|h
  · simp [Real.sign_of_neg h]
  · simp [h]
  simp [Real.sign_of_pos h]

namespace Model
variable (b : Model ι)

def error (g : Geometry) : Lines ι := fun i r =>
  b.pull g b.U i r + (-Real.sign r) • b.pull g b.Q i r

lemma track_sign (g : Geometry) (n : ℕ) :
    b.Track g.r₀ n (fun _ r _ => -Real.sign r) := by
  have ht := b.periodic_coeff n (contDiff_const (c:=(1:ℝ)))
    (T:=1) (fun _ => rfl) one_pos (R:=g.r₀) (c:=fun _ r => -Real.sign r) one_pos
    (fun _ r _ => sign_bd r)
  simpa only [Pi.smul_def,smul_eq_mul,mul_one] using ht

lemma smooth_pull (hg : g.Admissible) {F : ι → Field} (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (i : ι) (r : ℝ) : ContDiff ℝ ∞ (b.pull g F i r) :=
  (hf i).comp (b.path_smooth hg i r)

lemma derivative_error (hg : g.Admissible) : b.D (b.error g) =
    b.D (b.pull g b.U) + (fun _ r _ => -Real.sign r) * b.D (b.pull g b.Q) := by
  funext i r y
  have hu := (b.smooth_pull hg b.us i r).differentiable (by simp) y
  have hq := (b.smooth_pull hg b.q_smooth i r).differentiable (by simp) y
  simp only [D,error,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,
    deriv_add hu (hq.const_smul (-Real.sign r)),deriv_const_smul _ hq,smul_eq_mul]
  ring

lemma error_eq (i : ι) (r y : ℝ) (hs : Real.sign (b.q (g.tube y r)) = Real.sign r) :
    b.error g i r y = b.U i (b.path g i r y) - |b.Q i (b.path g i r y)| := by
  simp only [error,pull,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,b.q_eq,
    b.path_eq,abs_div,abs_of_pos (b.pos i),← hs,neg_mul,← mul_div_assoc,sign_abs,neg_div,sub_eq_add_neg]

lemma all_error (hg : g.Admissible) (ho : tubeSet g ⊆ b.O)
    (he : EqOn b.q g.q (tubeSet g)) (n : ℕ) : b.Track g.r₀ n (b.error g) := by
  induction n with
  | zero =>
    refine ⟨fun i r => (b.smooth_pull hg b.us i r).add
      ((b.smooth_pull hg b.q_smooth i r).const_smul (-Real.sign r)),
      b.C,b.cp,Eventually.of_forall (fun _ i _ r hr y => ?_)⟩
    obtain ⟨hm,hs⟩ := tube_valid hg y hr
    rw [b.error_eq i r y (by rw [he hm,hs])]
    exact b.size _ _ (by rw [b.path_eq];exact ho hm)
  | succ n ih =>
    refine ⟨ih,?_⟩
    rw [b.derivative_error hg]
    exact (track_D hg ho b.us (b.derivatives n)).add
      ((b.track_sign _ n).mul (track_D hg ho b.q_smooth (b.q_derivatives n)))

end Model

end Tangential.Wall.Layer
