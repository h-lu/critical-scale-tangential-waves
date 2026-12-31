module
public import Proofs.Monotonicity

/-! From the frozen Γ operator to the ordinary derivatives in σ = s²/2.
The boundary at σ = 0 will be treated separately by monotone convergence. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

def EvenSmooth (f : Line) := Axial (liftLine f)
variable {f g : Line} {W : Field} {t : ℝ}

lemma Axial.section_even (h : Axial W) (z : ℝ) : EvenSmooth (fun s => W (s,z)) :=
  ⟨h.smooth.comp (contDiff_fst.prodMk contDiff_const),fun s _ => h.even s z⟩

namespace EvenSmooth
variable (h : EvenSmooth f)
include h

lemma smooth : ContDiff ℝ ∞ f :=
  (show Axial (liftLine f) from h).smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))
lemma diff : Differentiable ℝ f := h.smooth.differentiable (by simp)
lemma even (s : ℝ) : f (-s) = f s := (show Axial (liftLine f) from h).even s 0
lemma axis : deriv f 0 = 0 := (show Axial (liftLine f) from h).axis 0
lemma coord (s : ℝ) : s * Gamma f s = -deriv f s := (show Axial (liftLine f) from h).coord (s,0)
lemma gamma : EvenSmooth (Gamma f) := (show Axial (liftLine f) from h).next
lemma iter (n : ℕ) : EvenSmooth (Gamma^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.gamma
lemma sub (hg : EvenSmooth g) : EvenSmooth (f-g) :=
  (show Axial (liftLine f) from h).sub hg
lemma neg : EvenSmooth (-f) := (show Axial (liftLine f) from h).neg
lemma smul (a : ℝ) : EvenSmooth (a • f) := (show Axial (liftLine f) from h).smul _
lemma rescale (a r : ℝ) : EvenSmooth (scaleLine a r f) := by
  refine ⟨contDiff_line (contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id))),?_⟩
  intro s z
  simp [liftLine,scaleLine,h.even]

end EvenSmooth

namespace Moments
def inTime (f : Line) : Line := fun t => f (Real.sqrt (2*t))

lemma eval (h : EvenSmooth f) (s : ℝ) : inTime f (s^2/2) = f s := by
  rw [inTime,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
  rw [abs_of_nonpos hs,h.even]

lemma cont (h : EvenSmooth f) : Continuous (inTime f) :=
  h.smooth.continuous.comp (continuous_const.mul continuous_id).sqrt

lemma smooth (h : EvenSmooth f) : ContDiffOn ℝ ∞ (inTime f) (Ioi 0) :=
  h.smooth.comp_contDiffOn ((contDiffOn_const.mul contDiffOn_id).sqrt (by
    intro t ht
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (mem_Ioi.mp ht)).ne'))

lemma derivative (h : EvenSmooth f) (ht : 0 < t) :
    HasDerivAt (inTime f) (-inTime (Gamma f) t) t := by
  have ht' : 0 < 2*t := by positivity
  have hr := Real.sqrt_pos.mpr ht'
  have hs := (Real.hasDerivAt_sqrt ht'.ne').comp t ((hasDerivAt_id' t).const_mul 2)
  convert (h.diff _).hasDerivAt.comp t hs using 1 <;> try rfl
  rw [inTime,Gamma,ite_eq_right hr.ne']
  simp only [Function.comp_apply]
  field_simp

lemma iter (h : EvenSmooth f) (n : ℕ) (ht : 0 < t) :
    iteratedDeriv n (inTime f) t = (-1:ℝ)^n * inTime (Gamma^[n] f) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (inTime f) =ᶠ[𝓝 t]
        (fun x => (-1:ℝ)^n * inTime (Gamma^[n] f) x) :=
      (lt_mem_nhds ht : Ioi 0 ∈ 𝓝 t).mono fun _ hx => ih hx
    rw [iteratedDeriv_succ,he.deriv_eq,((derivative (h.iter n) ht).const_mul _).deriv,
      Function.iterate_succ_apply',pow_succ]
    ring

lemma signed (h : EvenSmooth f) (n : ℕ) (ht : 0 < t) :
    (-1:ℝ)^n * iteratedDeriv n (inTime f) t = inTime (Gamma^[n] f) t := by
  rw [iter h n ht,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

end Moments
end Tangential

