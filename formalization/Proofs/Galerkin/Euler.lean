module
public import Proofs.Galerkin.Variation

/-! Euler equation and a codimension-one lower bound for the Hessian. -/
public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory Set Filter
variable {c : Cells} {T : ℝ} {f g : Field} {b : Frame c T} {s : Finset Index}

lemma E_expand (hc : c.Lines) (hf : Strong c.upper T f) (hg : Strong c.upper T g) (a : ℝ) :
    E c.upper T (f+a • g) = E c.upper T f + 2*a*pair (some T) g (A c.upper f) +
      a^2*E c.upper T g := by
  have hU := hc.1.lift
  rw [E,E,E,← energy_self,← energy_self,← energy_self,
    jet_add hf.diff (hg.smul a).diff,jet_smul,
    energy_add hU hf.form (hg.form.smul a) (hf.form.add (hg.form.smul a)),
    energy_comm _ _ (jet f),energy_comm _ _ (a • jet g),
    energy_add hU hf.form (hg.form.smul a) hf.form,
    energy_add hU hf.form (hg.form.smul a) (hg.form.smul a),energy_smul,energy_smul,
    energy_comm _ _ (jet f) (a • jet g),energy_smul,energy_comm _ _ (jet g) (a • jet g),energy_smul,
    hf.weak hg.form]
  simp only [jet]; ring

namespace Frame

lemma in_span (h : f ∈ range (b.synth s)) : Regular c.upper T f := by
  obtain ⟨a,rfl⟩ := h
  exact b.reg s a

lemma scale_span (h : f ∈ range (b.synth s)) (a : ℝ) : a • f ∈ range (b.synth s) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨a • d,map_smul ..⟩

lemma add_span (h : f ∈ range (b.synth s)) (k : g ∈ range (b.synth s)) :
    f+g ∈ range (b.synth s) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,map_add ..⟩

namespace Maximum
variable (h : b.Maximum s f)
include h
lemma regular : Regular c.upper T f := in_span h.mem
lemma upper : cubic T f ≤ T⁻¹+2 := by
  have hm := h.regular.base
  obtain ⟨hi,hh⟩ := StripTrace.fourth b.lines hm.diff hm.form
  change N T (f*f) ≤ (T⁻¹+2)*E c.upper T f at hh
  rw [h.norm,mul_one] at hh
  have hn : N T f ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (mass_E b.lines hm.form).trans_eq h.norm
  exact ((le_abs_self _).trans (pair_abs_le hi hm.l2)).trans
    ((mul_le_of_le_one_right (massNorm_nonneg _ _) hn).trans hh)

lemma optimal (hg : g ∈ range (b.synth s)) :
    cubic T g^2 ≤ cubic T f^2 * E c.upper T g^3 := by
  by_cases he : g = 0
  · simp [he,cubic,tri,pair]; exact mul_nonneg (sq_nonneg _) (pow_nonneg
      (nonneg b.lines (in_span (he ▸ hg)).base.form) _)
  have hp := E_pos b.lines (in_span hg).base he
  have hs : normalize c.upper T g ∈ range (b.synth s) := scale_span hg _
  have hn := normalized_E hp
  have h1 := h.best _ hs hn
  have h2 := h.best _ (scale_span hs (-1)) (by rw [E_smul,hn]; norm_num)
  rw [cubic_smul] at h2
  have hh : |cubic T (normalize c.upper T g)| ≤ cubic T f := abs_le.mpr ⟨by linarith,h1⟩
  rw [normalize,cubic_smul,abs_mul,abs_of_pos (by positivity : 0 < (Real.sqrt (E c.upper T g))⁻¹^3),
    inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt hp.le,mul_comm] at h3
  exact h3

lemma stationary (hg : g ∈ range (b.synth s)) :
    tri T f f g = cubic T f * pair (some T) g (A c.upper f) ∧
    2*cubic T f*tri T g g f ≤ cubic T f^2*E c.upper T g + tri T f f g^2 := by
  refine variations (d := cubic T g) h.positive fun t => ?_
  have hh := h.optimal (add_span h.mem (scale_span hg t))
  rw [cubic_expand b.lines h.regular (in_span hg),E_expand b.lines h.regular.base
    (in_span hg).base,h.norm] at hh
  exact hh

end Maximum
end Frame
end Tangential.Galerkin

