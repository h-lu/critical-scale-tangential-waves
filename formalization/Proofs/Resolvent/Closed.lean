module
public import Proofs.Resolvent.Space

@[expose] public noncomputable section
namespace Tangential.Wall.Domain
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} (h : Domain S)

lemma include_bound [CompactSpace (↥(closure S))] (f : Space S) :
    ‖h.includeMass f‖ ≤ ‖h.includeMass 1‖ * ‖f‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ae_include f,h.ae_include 1,ae_restrict_mem h.opened.measurableSet]
    with x hx hy hm
  rw [hx,hy,extend_apply _ (subset_closure hm),extend_apply _ (subset_closure hm),
    ContinuousMap.one_apply,norm_one,mul_one]
  exact f.norm_coe_le_norm _

lemma include_cont : Continuous h.includeMass := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp h.compact
  exact (h.includeMass.mkContinuous _ h.include_bound).continuous

def solve (f : H S) : Space S := restrict (h.resolvent f).choose_spec.1

lemma include_solve (f : H S) : h.includeMass (h.solve f) = J S (inverse S f) :=
  Lp.ext ((h.ae_restrict _).trans (h.resolvent f).choose_spec.2.symm)

def readL : H S →ₗ[ℝ] Space S where
  toFun := h.solve
  map_add' f g := h.injective (by simp only [map_add,h.include_solve])
  map_smul' t f := h.injective (by simp only [RingHom.id_apply,map_smul,h.include_solve])

lemma readL_eq (f : H S) : h.includeMass (h.readL f) = J S (inverse S f) := h.include_solve f

lemma read_cont : Continuous h.readL := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp h.compact
  apply h.readL.continuous_of_seq_closed_graph
  intro f x y hf hg
  apply h.injective
  rw [h.readL_eq]
  have he := (h.include_cont.tendsto y).comp hg
  simp only [Function.comp_def,h.readL_eq] at he
  exact tendsto_nhds_unique he (((J S).continuous.comp (inverse S).continuous).continuousAt.tendsto.comp hf)

def reader : H S →L[ℝ] Space S := ⟨h.readL,h.read_cont⟩

lemma reader_ae (f : H S) :
    ⇑(J S (inverse S f)) =ᵐ[μ S] extend (h.reader f) := by
  rw [← h.readL_eq]
  exact h.ae_include _

lemma reader_eq {u : Field} (hu : ContinuousOn u (closure S)) {f : H S}
    (he : ⇑(J S (inverse S f)) =ᵐ[μ S] u) : h.reader f = restrict hu := by
  apply h.injective
  change h.includeMass (h.readL f) = _
  rw [h.readL_eq]
  exact Lp.ext (he.trans (h.ae_restrict hu).symm)

end Tangential.Wall.Domain
