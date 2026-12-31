module
public import Proofs.Fourier.Green

/-! From a complete separated expansion to counts in the R2 sense.
The low eigenvalue labels may be any finite type, including the empty type. -/
public noncomputable section
namespace Tangential.RealBasis
open MeasureTheory Set
variable {t : Option ℝ} {ι κ : Type*} [Fintype κ] {b : ι → Field} {U : Field}
  {μ : ι → ℝ} {a : ℝ} (hb : RealBasis t b) (he : ∀ i, StrongMode t U (μ i) (b i))
  (j : κ → ι) (hj : Function.Injective j)
include hb he hj

theorem count_below (hu : Matched U) (hl : ∀ i, μ (j i) < a)
    (ha : ∀ k, μ k < a → ∃ i, k = j i) :
    Count ℝ (Below (CellForm t) (cellMass t) (cellQ t U) a) (Fintype.card κ) := by
  have ho (i k) (h : i ≠ k) := hb.orth (j i) (j k) (hj.ne h)
  constructor
  · apply at_least_below (b := fun i => jet (b (j i))) hu
      (fun i => (he (j i)).below (hl i) (by rw [hb.unit]; exact one_pos)) ho
    intro i k hik
    rw [(he (j i)).energy_left (he (j k)).form,show (jet (b (j k))).1 = b (j k) from rfl,
      ho i k hik,mul_zero]
  · apply at_most_below (fun i => hb.l2 (j i))
    intro v hv hv'
    apply hb.minmax hu he hv
    intro k hk
    obtain ⟨i,rfl⟩ := ha k hk
    exact hv' i

theorem count_kernel (hl : ∀ i, μ (j i) = a) (ha : ∀ k, μ k = a → ∃ i, k = j i) :
    Count ℝ (fun v => CellKernel t (fun x => U x - a/2) v ∧ v ≠ 0) (Fintype.card κ) := by
  have ho (i k) (h : i ≠ k) := hb.orth (j i) (j k) (hj.ne h)
  constructor
  · refine at_least_kernel (b := fun i => b (j i)) ?_ (fun i => by rw [hb.unit]; exact one_pos) ho
    intro i
    rw [← hl i]
    exact (he (j i)).kernel
  · apply at_most_kernel (fun i => hb.l2 (j i))
    intro v hv hv'
    refine hv.2.1.eq_zero hv.1.continuous (hb.total v hv.2.2.1 (fun k => ?_))
    by_cases h : μ k = a
    · obtain ⟨i,rfl⟩ := ha k h
      exact hv' i
    exact hv.orthogonal (he k) h

end Tangential.RealBasis

