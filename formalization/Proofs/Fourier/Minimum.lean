module
public import Proofs.Fourier.Total

/-! Min-max on the full weak form domain. Finite projections use the weak
eigenvalue identity, and the residual is controlled from below uniformly. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
variable {t : Option ℝ} {ι : Type*} {b : ι → Field} {U : Field}
  {μ : ι → ℝ} {v w : Jet} {a : ℝ}

lemma Matched.semibounded (h : Matched U) :
    ∃ M : ℝ, ∀ t v, CellForm t v → -M * pair t v.1 v.1 ≤ energy t U v v := by
  obtain ⟨B,hB⟩ := h.2.2
  refine ⟨2*B,fun t v hv => ?_⟩
  rw [energy_self,q_eq,pair_self,sqMass,← integral_const_mul]
  apply integral_mono (hv.int_mass.const_mul _) (hv.int_density h)
  intro x
  have hl : -(2*B) ≤ 2 * U x := by linarith [(abs_le.mp (hB x trivial)).1,abs_nonneg x.1]
  simp only [density,one_mul]
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (v.1 x)),sq_nonneg (v.2.1 x),sq_nonneg (v.2.2 x)]

lemma residual_energy (hu : Matched U) (hv : CellForm t v) (hw : CellForm t w)
    (ho : energy t U w (v-w) = 0) :
    energy t U (v-w) (v-w) = energy t U v v - energy t U w v := by
  rw [energy_sub hu hv hw (hv.sub hw),ho,sub_zero,energy_comm,energy_sub hu hv hw hv]

lemma residual_mass (hv : CellForm t v) (hw : CellForm t w)
    (ho : pair t w.1 (v-w).1 = 0) :
    pair t (v-w).1 (v-w).1 = pair t v.1 v.1 - pair t w.1 v.1 := by
  rw [Prod.fst_sub] at ho ⊢
  rw [pair_sub hv.l2 hw.l2 (hv.l2.sub hw.l2),ho,sub_zero,pair_comm,pair_sub hv.l2 hw.l2 hv.l2]

def finitePart (t : Option ℝ) (b : ι → Field) (v : Jet) (s : Finset ι) : Jet :=
  ∑ i ∈ s, pair t v.1 (b i) • jet (b i)

namespace RealBasis
variable (hb : RealBasis t b)
include hb

lemma proj_pair (v : Jet) (s : Finset ι) {f : Field} (hf : L2Cell t f) :
    pair t (finitePart t b v s).1 f =
      ∑ i ∈ s, pair t v.1 (b i) * pair t (b i) f := by
  rw [finitePart,fst_jet_sum]
  simp only [Prod.smul_fst,jet]
  rw [pair_sum (b := fun i => pair t v.1 (b i) • b i) s (fun i _ => (hb.l2 i).const_smul _) hf]
  simp only [pair_smul]

lemma proj_residual (hv : CellForm t v) (s : Finset ι) (hw : CellForm t (finitePart t b v s))
    {i : ι} (hi : i ∈ s) : pair t (b i) (v-finitePart t b v s).1 = 0 := by
  classical
  rw [pair_comm,Prod.fst_sub,pair_sub hv.l2 hw.l2 (hb.l2 i),hb.proj_pair v s (hb.l2 i)]
  simp [hb.delta,hi]

omit hb in
lemma proj_energy (hu : Matched U) (he : ∀ i, StrongMode t U (μ i) (b i))
    (v : Jet) (s : Finset ι) (hw : CellForm t w) :
    energy t U (finitePart t b v s) w =
      ∑ i ∈ s, pair t v.1 (b i) * (μ i * pair t (b i) w.1) := by
  rw [finitePart,energy_sum hu _ (fun i _ => (he i).form.smul _) hw]
  simp only [energy_smul,fun i => (he i).energy_left hw]

theorem minmax (hu : Matched U) (he : ∀ i, StrongMode t U (μ i) (b i))
    (hv : CellForm t v) (ho : ∀ i, μ i < a → pair t v.1 (b i) = 0) :
    a * cellMass t v ≤ cellQ t U v := by
  obtain ⟨M,hM⟩ := hu.semibounded
  suffices hs : (a+M)*pair t v.1 v.1 ≤ energy t U v v + M*pair t v.1 v.1 by
    rw [energy_self,pair_self] at hs
    unfold cellMass
    linarith
  apply le_of_tendsto ((hb.parseval hv.l2).mul_left (a+M))
  apply Eventually.of_forall
  intro s
  let w := finitePart t b v s
  have hw : CellForm t w := CellForm.sum hv.pair.1.val _ (fun i _ => (he i).form.smul _)
  have hz (i) (hi : i ∈ s) : pair t (b i) (v-w).1 = 0 := hb.proj_residual hv s hw hi
  have hz1 : pair t w.1 (v-w).1 = 0 := by
    rw [hb.proj_pair v s (hv.sub hw).l2]
    exact Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero]
  have hz2 : energy t U w (v-w) = 0 := by
    rw [proj_energy hu he v s (hv.sub hw)]
    exact Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero,mul_zero]
  have hr := hM t _ (hv.sub hw)
  rw [residual_energy hu hv hw hz2,residual_mass hv hw hz1] at hr
  have hm : pair t w.1 v.1 = ∑ i ∈ s, pair t v.1 (b i)^2 := by
    rw [hb.proj_pair v s hv.l2]
    exact Finset.sum_congr rfl fun i _ => by rw [pair_comm t (b i),sq]
  have hl : a * pair t w.1 v.1 ≤ energy t U w v := by
    rw [hm,Finset.mul_sum,proj_energy hu he v s hv]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pair_comm t (b i),mul_left_comm _ (μ i),← sq]
    rcases lt_or_ge (μ i) a with h|h
    · simp [ho i h]
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rw [← Finset.mul_sum,← hm]
  linarith

end RealBasis
end Tangential

