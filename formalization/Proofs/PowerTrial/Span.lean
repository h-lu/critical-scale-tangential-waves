module
public import Proofs.PowerTrial.Support

/-! Dimension and Rayleigh quotient on a family of disjoint scalar directions. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

open Module PowerSpace

variable [Fintype ι] {v : ι → PowerForm.D} {B : PowerSpace.Form PowerForm.D}

lemma test_sum (ho : ∀ i j, i ≠ j → B (v i) (v j) = 0) (s : ι → ℝ) (i : ι) :
    B (v i) (∑ j, s j • v j) = s i * B (v i) (v i) := by
  rw [map_sum,Finset.sum_eq_single i,map_smul,smul_eq_mul]
  · intro j _ hj
    rw [map_smul,ho i j (Ne.symm hj),smul_zero]
  simp

lemma total (ho : ∀ i j, i ≠ j → B (v i) (v j) = 0) (s : ι → ℝ) :
    B (∑ j, s j • v j) (∑ j, s j • v j) = ∑ j, s j^2 * B (v j) (v j) := by
  rw [map_sum B,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,test_sum ho,sq,mul_assoc]

lemma dimension (hp : ∀ i, 0 < mass (v i) (v i))
    (ho : ∀ i j, i ≠ j → mass (v i) (v j) = 0) :
    finrank ℝ (Submodule.span ℝ (range v)) = Fintype.card ι := by
  refine finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun s hs i => ?_)
  have hh := test_sum ho s i
  rw [hs,map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (hp i).ne'

lemma quotient (hm : ∀ i j, i ≠ j → mass (v i) (v j) = 0)
    (ho : ∀ i j, i ≠ j → B (v i) (v j) = 0) (hb : ∀ i, B (v i) (v i) ≤ a * mass (v i) (v i))
    (x : PowerForm.D) (hx : x ∈ Submodule.span ℝ (range v)) : B x x ≤ a * mass x x := by
  obtain ⟨s,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [total ho,total hm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (hb i) (sq_nonneg (s i))).trans_eq (by ring)

lemma span (e : Model c W R ρ k d) {J : ι → Set ℝ}
    (hs : ∀ i, J i ⊆ I) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hv : ∀ i, v i ∈ scalar R ∧ Lives (J i) (v i) ∧ 0 < mass (v i) (v i) ∧
      e.A (v i) (v i) ≤ a * mass (v i) (v i)) :
    ∃ S : Submodule ℝ PowerForm.D, FiniteDimensional ℝ S ∧ S ≤ scalar R ∧ S ≤ supported I ∧
      finrank ℝ S = Fintype.card ι ∧ ∀ x ∈ S, e.A x x ≤ a * mass x x := by
  have ho (i j) (h : i ≠ j) :=
    off (hv i).2.1 (hv j).2.1 (hd _ _ h) e.moderate ρ k
  have hm (i j) (h : i ≠ j) := (ho i j h).1
  refine ⟨Submodule.span ℝ (range v),FiniteDimensional.span_of_finite _ (finite_range _),
    Submodule.span_le.mpr ?_,Submodule.span_le.mpr ?_,
    dimension (fun i => (hv i).2.2.1) hm,
    quotient hm (fun i j h => (ho i j h).2) (fun i => (hv i).2.2.2)⟩
  · rintro _ ⟨i,rfl⟩
    exact (hv i).1
  rintro _ ⟨i,rfl⟩
  exact (hv i).2.1.mono (hs i)

end Tangential.PowerTrial
