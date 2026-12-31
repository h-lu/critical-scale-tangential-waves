module
public import Proofs.Sections.Ratios

/-! Lemma 3.2, including the two ratios and the precise change of
variables for the potential, operator and second tangential derivative. -/
public noncomputable section
namespace Tangential
open Set

lemma ratio_scale {p : Line} (h : AntitoneOn p (Ici (0:ℝ))) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) : AntitoneOn (scaleLine a r p) (Ici 0) :=
  fun _ hs _ ht hst => mul_le_mul_of_nonneg_left
    (h (mul_nonneg hr hs) (mul_nonneg hr ht) (mul_le_mul_of_nonneg_left hst hr)) ha

lemma Af_scale (V f k : Line) (a r : ℝ) :
    Af (scaleLine (r^2) r V) (scaleLine (r^2) r f) (scaleLine a r k) =
    scaleLine (a*r^2) r (Af V f k) := by
  ext s
  rw [Af,deriv_scaleLine,deriv_scaleLine]
  simp only [scaleLine,Af]
  ring

namespace Cells.Lines
variable {c : Cells} {W : Field} (hc : c.Lines)
include hc

lemma V_rescale : c.V = scaleLine (c.unitScale^2) c.unitScale ((2:ℝ) • c.upper) := by
  rw [V_scale,hc.unitScale_sq]
  ext s
  simp only [scaleLine,Pi.smul_apply,smul_eq_mul]
  ring

lemma ratios (h : WaveOrPulse c.upper W) :
    let f := crest (c.normalized W)
    let k := crestK (c.normalized W)
    AntitoneOn (f := k/f) (Ici 0) ∧
    AntitoneOn (fun s => -Af c.V f k s / k s) (Ici 0) := by
  dsimp only
  have hV := hc.isUpper
  have hr := hc.unitScale_pos
  have hp := sq_pos_of_pos hr
  rw [crest_scale,curvature_scale c (h.positive.axial hV),← hc.unitScale_sq,
    hc.V_rescale,Af_scale]
  constructor
  · convert ratio_scale (Sections.first_ratio h hV) hp.le hr.le using 1
    ext s
    simp only [Pi.div_apply,scaleLine]
    field_simp
  · convert ratio_scale (Sections.second_ratio h hV) hp.le hr.le using 1
    ext s
    simp only [scaleLine]
    field_simp

theorem monotonicity : c.CrestMonotonicity := by
  intro W h
  obtain ⟨hk,hf,hk',hg⟩ := hc.crest_signs h
  exact ⟨hk,hc.potential_complete,hf,hk',hg,hc.ratios h⟩

end Cells.Lines

theorem Support.normal_monotonicity : ∃ c : Cells, c.Lines ∧ c.CrestMonotonicity := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.monotonicity⟩

end Tangential

