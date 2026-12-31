module
public import Proofs.Galerkin.Equation

/-! Strong mass convergence on the actual regions and representatives. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

structure InMass (t : Option ℝ) (F : ℕ → Field) (f : Field) : Prop where
  l2 : ∀ n, L2Cell t (F n)
  last : L2Cell t f
  tendsto : Tendsto (fun n => (l2 n).toLp _) atTop (𝓝 (last.toLp _))

namespace InMass
variable {t : Option ℝ} {F G : ℕ → Field} {f g : Field} {a : ℝ} {r : ℕ → ℝ}

lemma of_norm (h : ∀ n, L2Cell t (F n)) (hf : L2Cell t f)
    (he : Tendsto (fun n => massNorm t (F n-f)) atTop (𝓝 0)) : InMass t F f := by
  refine ⟨h,hf,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simpa only [massNorm_dist] using he

lemma const (h : L2Cell t f) : InMass t (fun _ => f) f :=
  ⟨fun _ => h,h,tendsto_const_nhds⟩

variable (h : InMass t F f)
include h

lemma diff : Tendsto (fun n => massNorm t (F n-f)) atTop (𝓝 0) := by
  simpa only [massNorm_dist] using tendsto_iff_dist_tendsto_zero.mp h.tendsto

lemma norm : Tendsto (fun n => massNorm t (F n)) atTop (𝓝 (massNorm t f)) := by
  simpa only [massNorm_lp] using h.tendsto.norm

lemma pair (k : InMass t G g) :
    Tendsto (fun n => Tangential.pair t (F n) (G n)) atTop (𝓝 (Tangential.pair t f g)) := by
  have he := h.tendsto.inner (𝕜 := ℝ) k.tendsto
  simpa only [fun n => pair_of_ae (h.l2 n).coeFn_toLp (k.l2 n).coeFn_toLp,
    pair_of_ae h.last.coeFn_toLp k.last.coeFn_toLp] using he

lemma add (k : InMass t G g) : InMass t (fun n => F n+G n) (f+g) := by
  refine ⟨fun n => (h.l2 n).add (k.l2 n),h.last.add k.last,?_⟩
  simpa only [h.last.toLp_add k.last,fun n => (h.l2 n).toLp_add (k.l2 n)] using h.tendsto.add k.tendsto

lemma sub (k : InMass t G g) : InMass t (fun n => F n-G n) (f-g) := by
  refine ⟨fun n => (h.l2 n).sub (k.l2 n),h.last.sub k.last,?_⟩
  simpa only [h.last.toLp_sub k.last,fun n => (h.l2 n).toLp_sub (k.l2 n)] using h.tendsto.sub k.tendsto

lemma smul (hr : Tendsto r atTop (𝓝 a)) : InMass t (fun n => r n • F n) (a • f) := by
  refine ⟨fun n => (h.l2 n).const_smul _,h.last.const_smul _,?_⟩
  simpa only [fun n => (h.l2 n).toLp_const_smul (r n),h.last.toLp_const_smul a] using
    hr.smul h.tendsto

lemma subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : InMass t (F ∘ φ) f :=
  ⟨fun n => h.l2 (φ n),h.last,h.tendsto.comp hφ⟩

lemma aeseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ x ∂volume.restrict (region t), Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨φ,hφ,he⟩ := (tendstoInMeasure_of_tendsto_Lp h.tendsto).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [he,ae_all_iff.mpr (fun n => (h.l2 n).coeFn_toLp),h.last.coeFn_toLp] with x hx hg hh
  rw [← hh]
  exact hx.congr' (Eventually.of_forall fun n => hg (φ n))

end InMass
end Tangential

