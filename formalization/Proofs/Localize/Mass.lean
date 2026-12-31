module
public import Proofs.Localize.Equation

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {S O : Set Pt} {a : SupField} {b : Jet} {F η ζ : Field}

structure Data (S O : Set Pt) (a : SupField) (b : Jet) (F : Field) : Prop where
  patch : Agree S D O
  coeff : ContDiff ℝ ∞ (a : Field)
  moving : ContDiff ℝ ∞ (move a)
  form : HOne S b
  load : L S F
  weak : Shear.Eqn S a b F

namespace Data
variable (h : Data S O a b F)
include h

lemma element (hc : Cut O η) : ∃ w : V, Rep w (chop η b) :=
  encode (h.patch.chop hc h.form)

lemma source (hc : Cut O η) : ∃ f : M, ⇑f =ᵐ[μ D] η*F :=
  ⟨(h.patch.image hc h.load).toLp _,(h.patch.image hc h.load).coeFn_toLp⟩

lemma gain {n : ℕ} (hc : Cut O η) (hp : Padded η ζ) {u w : V}
    (hu : Rep u (chop ζ b)) (hw : Rep w (chop η b)) {f : M}
    (hf : ⇑f =ᵐ[μ D] η*F) (hh : High n u) (hr : Reg n f) :
    High (n+1) w := by
  rw [← chop_chop b hc hp] at hw
  exact local_gain h.patch.opened hc hu hw hf (h.patch.localize hc hp h.weak) h.moving hh hr

lemma once (hc : Cut O η) {u : V} (hu : Rep u (chop η b)) : High 1 u := by
  obtain ⟨ζ,hζ,hp⟩ := hc.pad h.patch.opened
  obtain ⟨w,hw⟩ := h.element hζ
  obtain ⟨f,hf⟩ := h.source hc
  exact h.gain hc hp hw hu hf (high_zero _) (reg_zero _)

lemma near {p : Pt} (hp : p ∈ O) :
    ∃ P : Set Pt, IsOpen P ∧ p ∈ P ∧ P ⊆ O ∧ ∃ U : SupField,
      b.1 =ᵐ[μ (side P)] (U : Field) := by
  obtain ⟨η,hη,he⟩ := cut_at (h.patch.opened.mem_nhds hp)
  obtain ⟨P,hP,ho,hm⟩ := mem_nhds_iff.mp (he.and
    (show ∀ᶠ x in 𝓝 p, x ∈ O from h.patch.opened.mem_nhds hp))
  obtain ⟨w,hw⟩ := h.element hη
  refine ⟨P,ho,hm,fun z hz => (hP hz).2,read w,?_⟩
  filter_upwards [on_side P (hw.val.symm.trans (h.once hη hw).read),
    ae_restrict_mem (side_open ho).measurableSet] with z hz h₁
  change η z*b.1 z = _ at hz
  rwa [show η z = 1 from (hP h₁.2).1,one_mul] at hz

end Data
end Flat

variable {S O : Set Pt} {b : Jet} {c : Shear} {F : Field}

lemma Patch.data (h : Patch S c O) (hs : IsOpen S) (hb : HOne S b) (hf : L S F)
    (he : equation S b F) : Flat.Data (c.dom S) O c.a (c.lift b) (F ∘ c.φ) :=
  ⟨h.agree hs,c.coeff,c.moving,c.lift_form hs hb,hf.comp_measurePreserving (c.mapped hs),
    (c.eqn_iff hs hb).mp he⟩

lemma Patch.back_ae (h : Patch S c O) (hs : IsOpen S) {f g : Field}
    (he : f ∘ c.φ =ᵐ[μ (Flat.side O)] g) :
    f =ᵐ[μ (S ∩ (c.φ.symm ⁻¹' O))] g ∘ c.φ.symm := by
  have hi : MeasurePreserving c.φ.symm (μ (S ∩ (c.φ.symm ⁻¹' O))) (μ (Flat.side O)) := by
    have hh := (c.inverse_map hs).restrict_preimage h.opened.measurableSet
    unfold μ at *
    rw [Measure.restrict_restrict h.opened.measurableSet,
      Measure.restrict_restrict (h.opened.preimage c.φ.symm.continuous).measurableSet,
      inter_comm O,inter_comm _ S,h.side_eq] at hh
    exact hh
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
    he.comp_tendsto hi.quasiMeasurePreserving.tendsto_ae

end Tangential.Wall
