module
public import Proofs.Galerkin.Euler

/-! The true residual is the discarded Fourier tail of the square. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory Set Filter
variable {c : Cells} {T : ℝ} {f g : Field} {b : Frame c T} {s : Finset Index}

lemma orthogonal_zero (hf : f ∈ range (b.synth s))
    (h : ∀ g ∈ range (b.synth s), pair (some T) f g = 0) : f = 0 := by
  have hv := (in_span hf).base
  have he := h f hf
  rw [← massNorm_sq,sq_eq_zero_iff] at he
  exact hv.allow.eq_zero hv.smooth.continuous (massNorm_zero hv.l2 he)

namespace Maximum
variable (h : b.Maximum s f)
include h

lemma A_mem : A c.upper f ∈ range (b.synth s) := by
  obtain ⟨a,rfl⟩ := h.mem
  exact ⟨_,(b.apply_A s a).symm⟩

lemma square_l2 : L2Cell (some T) (f*f) := h.regular.mul b.lines h.regular.base.l2

lemma equation : b.proj s (f*f) = cubic T f • A c.upper f := by
  let p := b.proj s (f*f)
  have hp : p ∈ range (b.synth s) := ⟨_,rfl⟩
  apply sub_eq_zero.mp
  apply orthogonal_zero (b := b) (s := s)
  · rw [sub_eq_add_neg,← neg_one_smul ℝ]
    exact add_span hp (scale_span (scale_span h.A_mem _) _)
  rintro _ ⟨a,rfl⟩
  rw [pair_sub (b.regular_proj s _).base.l2 (h.regular.base.image.const_smul _) (b.reg s a).base.l2,
    b.pair_proj s h.square_l2,pair_smul,pair_comm (some T) (A c.upper f)]
  exact sub_eq_zero.mpr (h.stationary ⟨a,rfl⟩).1

lemma mass_bound : N T f ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (mass_E b.lines h.regular.base.form).trans_eq h.norm

lemma square_bound : N T (f*f) ≤ T⁻¹ + 2 := by
  have hh := h.regular.base
  exact (StripTrace.fourth b.lines hh.diff hh.form).2.trans_eq (by
    change (T⁻¹+2)*E c.upper T f = _
    rw [h.norm,mul_one])

lemma op_bound (hg : cubic T b.seed ≤ cubic T f) :
    N T (A c.upper f) ≤ (T⁻¹+2)/cubic T b.seed := by
  have hb := (b.proj_norm s h.square_l2).trans h.square_bound
  rw [h.equation,N,massNorm_smul _ h.regular.base.image,abs_of_pos h.positive] at hb
  rw [le_div_iff₀ b.seed_pos,mul_comm (N T _)]
  exact (mul_le_mul_of_nonneg_right hg (massNorm_nonneg _ _)).trans hb

lemma hessian {v : Jet} (hv : CellForm (some T) v) :
    2*cubic T f*tri T (b.proj s v.1) (b.proj s v.1) f ≤
    cubic T f^2 * cellQ (some T) (liftLine c.upper) v + tri T f f (b.proj s v.1)^2 :=
  (h.stationary (g := b.proj s v.1) ⟨_,rfl⟩).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left (b.proj_energy s hv) (sq_nonneg _)) le_rfl)

end Maximum
end Tangential.Galerkin.Frame

