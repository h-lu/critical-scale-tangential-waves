module
public import Proofs.PowerRank.All

/-! Square-integral estimates for windows, normal slices, and weak tests. -/
@[expose] public noncomputable section
namespace Tangential.PowerNorm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerForm PowerSelect
open scoped RealInnerProductSpace

variable {α : Type} [MeasurableSpace α] {μ ν : Measure α}
  {f g u : α → ℝ} {B C t : ℝ}

structure Bound {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (B : ℝ) : Prop where
  mem : MemLp f 2 μ
  le : ‖mem.toLp f‖ ≤ B

lemma pair (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma square (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,pair]
  simp only [sq]

lemma exact_bound (hf : MemLp f 2 μ) : Bound μ f (√(∫ x, f x^2 ∂μ)) :=
  ⟨hf,by rw [← square hf,sqrt_sq (norm_nonneg _)]⟩

lemma from_square (hf : MemLp f 2 μ) (hB : 0 ≤ B) (h : (∫ x, f x^2 ∂μ) ≤ B^2) :
    Bound μ f B :=
  ⟨hf,by rw [← square hf] at h; exact le_of_sq_le_sq h hB⟩

namespace Bound
variable (h : Bound μ f B)
include h

lemma pos : 0 ≤ B := (norm_nonneg _).trans h.le

lemma diag : (∫ x, f x^2 ∂μ) ≤ B^2 := by
  rw [← square h.mem]
  exact pow_le_pow_left₀ (norm_nonneg _) h.le _

lemma weaken (he : B ≤ C) : Bound μ f C := ⟨h.mem,h.le.trans he⟩

lemma add (j : Bound μ g C) : Bound μ (f+g) (B+C) := by
  refine ⟨h.mem.add j.mem,?_⟩
  rw [MemLp.toLp_add h.mem j.mem]
  exact (norm_add_le _ _).trans (add_le_add h.le j.le)

lemma sub (j : Bound μ g C) : Bound μ (f-g) (B+C) := by
  refine ⟨h.mem.sub j.mem,?_⟩
  rw [MemLp.toLp_sub h.mem j.mem]
  exact (norm_sub_le _ _).trans (add_le_add h.le j.le)

lemma abs : Bound μ (fun x => |f x|) B := by
  refine from_square h.mem.abs h.pos ?_
  simpa only [sq_abs] using h.diag

lemma mono (hg : AEStronglyMeasurable g μ) (he : ∀ᵐ x ∂μ, |g x| ≤ |f x|) :
    Bound μ g B := by
  have hm := h.abs.mem.mono' hg (by simpa only [Real.norm_eq_abs] using he)
  refine from_square hm h.pos (le_trans (integral_mono_ae hm.integrable_sq
    h.mem.integrable_sq ?_) h.diag)
  filter_upwards [he] with x hx using sq_le_sq.mpr hx

lemma restrict (he : ν ≤ μ) : Bound ν f B :=
  from_square (h.mem.mono_measure he) h.pos ((integral_mono_measure he
    (Eventually.of_forall fun _ => sq_nonneg _) h.mem.integrable_sq).trans h.diag)

lemma scale (ht : 0 ≤ t) : Bound μ (fun x => t * f x) (t*B) := by
  have hm : MemLp (fun x => t * f x) 2 μ := h.mem.const_smul t
  refine from_square hm (mul_nonneg ht h.pos) ?_
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.diag (sq_nonneg _)

lemma cross (j : Bound μ g C) : |∫ x, f x * g x ∂μ| ≤ B*C := by
  rw [← pair h.mem j.mem]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h.le j.le (norm_nonneg _) h.pos)

lemma against (j : Bound μ g C) (ht : 0 ≤ t)
    (hu : ∀ᵐ x ∂μ, |u x| ≤ t * |f x| * |g x|) :
    |∫ x, u x ∂μ| ≤ t * B * C := by
  have he := h.abs.scale ht
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (he.mem.integrable_mul j.abs.mem)
    (by simpa only [Real.norm_eq_abs,Pi.mul_apply] using hu)).trans (le_of_abs_le (he.cross j.abs))

end Bound

end Tangential.PowerNorm
