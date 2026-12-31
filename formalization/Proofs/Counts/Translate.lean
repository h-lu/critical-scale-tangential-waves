module
public import Proofs.Counts.Cut

/-! Translation invariance on the plane for distributional jets. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

def shiftJet (v : Jet) (r : ℝ) : Jet := (shift v.1 r,shift v.2.1 r,shift v.2.2 r)

variable {v : Jet} {U f g : Field} {T : ℝ}

lemma shift_integral (f : Field) (r : ℝ) : (∫ x, shift f r x) = ∫ x, f x :=
  (move_preserving r).integral_comp (move_embedding r) f

lemma shift_integral_mul (f g : Field) (r : ℝ) :
    (∫ x, shift f r x*g x) = ∫ x, f x* shift g (-r) x := by
  rw [← shift_integral (fun x => f x*shift g (-r) x) r]
  simp [shift]

lemma shift_test {f : Field} (hf : testOn univ f) (r : ℝ) : testOn univ (shift f r) := by
  have he : shift f r = f ∘ Homeomorph.addRight ((0:ℝ),r) := by
    funext x; simp [shift]; congr 1; ext <;> simp
  exact ⟨smooth_shift hf.1 r,he ▸ hf.2.1.comp_homeomorph _,subset_univ _⟩

lemma shift_l2_none (hf : L2Cell none f) (r : ℝ) : L2Cell none (shift f r) := by
  simp only [L2Cell,region,Measure.restrict_univ] at hf ⊢
  exact hf.comp_measurePreserving (move_preserving r)

lemma l2_none_loc (hf : L2Cell none f) : LocallyIntegrableOn f univ := by
  simp only [L2Cell,region,Measure.restrict_univ] at hf
  exact (hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _

lemma CellForm.translate (h : CellForm none v) (r : ℝ) : CellForm none (shiftJet v r) := by
  have hv := shift_l2_none h.l2 r
  have hx := shift_l2_none h.2.1.1.2.1 r
  have hy := shift_l2_none h.2.1.1.2.2 r
  refine cellForm_iff.mpr ⟨⟨l2_none_loc hv,l2_none_loc hx,l2_none_loc hy,?_⟩,
    confined_iff.mpr ⟨⟨hv,hx,hy⟩,?_⟩,trivial,trivial,trivial⟩
  · intro φ hφ
    have hh := h.1.2.2.2 _ (shift_test hφ (-r))
    simp only [Measure.restrict_univ,dx_shift,dy_shift (hφ.1.differentiable (by simp))] at hh
    simp only [shiftJet,Measure.restrict_univ,shift_integral_mul]
    exact hh
  · exact shift_l2_none (confined_iff.mp h.2.1).2 r

lemma shift_mass (v : Jet) (r : ℝ) : cellMass none (shiftJet v r) = cellMass none v := by
  simp only [cellMass,sqMass,region,Measure.restrict_univ]
  exact shift_integral (fun x => v.1 x^2) r

lemma shift_energy (hp : Period U T) (v : Jet) :
    cellQ none U (shiftJet v T) = cellQ none U v := by
  have he : density U (shiftJet v T) = shift (density U v) T := by
    ext x
    have h : U (x.1,x.2+T) = U x := congrFun hp x
    simp only [density,shiftJet,shift,h]
  rw [q_eq,q_eq,he,region,Measure.restrict_univ,shift_integral]

lemma Negative.translate (h : Negative none U v) (hp : Period U T) :
    Negative none U (shiftJet v T) := by
  refine ⟨h.1.translate _,?_,?_⟩
  · rw [shift_mass]; exact h.2.1
  · rw [shift_energy hp,shift_mass]; exact h.2.2

end Tangential

