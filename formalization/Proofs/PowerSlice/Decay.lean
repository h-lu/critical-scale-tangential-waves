module
public import Proofs.PowerSlice.Fiber

/-! Uniform slice estimates for moving tests and a first normal moment of their limit. -/
@[expose] public noncomputable section
namespace Tangential.PowerSlice
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}


lemma slice_cont (hf : Continuous f) (z : ℝ) : Continuous (slice f z) :=
  hf.comp (continuous_id.prodMk continuous_const)

lemma tail (ha : 0 < a) (_hM : 0 < M) :
    ∃ B > 0, Bound volume (fun s => M*exp (-a*|s|)) B := by
  have hi := ModeReverse.tail ha 0
  simp only [zero_sub,neg_mul_eq_neg_mul] at hi ⊢
  have h := exact_bound (hi.const_mul M)
  exact ⟨_,lt_add_of_le_of_pos h.pos zero_lt_one,h.weaken (le_add_of_nonneg_right zero_lt_one.le)⟩

lemma test_bound (e : Test ρ H F f) :
    ∃ B > 0, ∀ᶠ n in atTop, ∀ z, Bound volume (slice (F n) z) B := by
  obtain ⟨a,M,ha,hM,he⟩ := e.fall
  obtain ⟨B,hB,h⟩ := tail ha hM
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with n hn z
  refine h.mono (slice_cont (e.smooth n).continuous z).aestronglyMeasurable ?_
  filter_upwards with s
  exact (hn (s,z)).trans (le_abs_self _)

lemma test_limit (e : Test ρ H F f) :
    ∃ B > 0, ∀ z, Bound volume (slice f z) B := by
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  obtain ⟨B,hB,h⟩ := tail ha hM
  refine ⟨B,hB,fun z => h.mono (slice_cont e.cont z).aestronglyMeasurable ?_⟩
  filter_upwards with s
  exact (he (s,z)).trans (le_abs_self _)

lemma moment (e : Test ρ H F f) :
    ∃ B > 0, ∀ z, Bound volume (fun s => s * f (s,z)) B := by
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  obtain ⟨B,hB,h⟩ := tail (half_pos ha) (div_pos hM (half_pos ha))
  refine ⟨B,hB,fun z => h.mono
    (continuous_id.mul (slice_cont e.cont z)).aestronglyMeasurable ?_⟩
  filter_upwards with s
  have hs : |s| ≤ exp (a/2*|s|) / (a/2) := by
    rw [le_div_iff₀ (half_pos ha),mul_comm]
    exact (le_add_of_nonneg_right zero_lt_one.le).trans (Real.add_one_le_exp _)
  rw [abs_mul]
  refine (mul_le_mul hs (he (s,z)) (abs_nonneg _) (by positivity)).trans (le_trans (le_of_eq ?_)
    (le_abs_self _))
  rw [div_mul_eq_mul_div,mul_left_comm,← exp_add,div_mul_eq_mul_div M]
  simp only
  rw [show a/2*|s| + -a*|s| = -(a/2)*|s| by ring]

end Tangential.PowerSlice
