module
public import Proofs.Direction.Frame

/-! The positive unit vector is smooth through a simple zero of the generating section. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def Spans (g R : Field) := ∀ t, ∃ a : ℝ, ∀ s, g (s,t) = a * R (s,t)

variable {f g R : Field} {z : ℝ}

lemma Frame.spans (h : Frame f R) : Spans f R := by
  intro t
  obtain ⟨a,ha,_⟩ := h.aligned t
  exact ⟨a,ha⟩

lemma Frame.length (h : Frame f R) {a : ℝ} (he : ∀ s, g (s,z) = a * R (s,z)) :
    sectionSq g z = a^2 := by
  have eq (s) : g (s,z) * g (s,z) = a^2 * (R (s,z) * R (s,z)) := by rw [he]; ring
  simp only [sectionSq,sectionInt,Pi.mul_apply,eq,integral_const_mul]
  exact (congrArg (a^2 * ·) (h.unit z)).trans (mul_one _)

lemma Frame.chart (h : Frame f R) (hg : SmoothRapid g) (hs : Spans g R)
    (hz : g (0,z) ≠ 0) : 0 < sectionSq g z ∧ NormalizedNear g R z := by
  constructor
  · obtain ⟨a,ha⟩ := hs z
    rw [h.length ha]
    exact sq_pos_of_ne_zero (left_ne_zero_of_mul ((ha 0) ▸ hz))
  have ex : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * g (0,z) := by
    rcases hz.lt_or_gt with h|h
    · exact ⟨-1,by simp,by simpa⟩
    exact ⟨1,by simp,by simpa⟩
  obtain ⟨σ,hσ,hp⟩ := ex
  have hc : Continuous (fun t => σ * g (0,t)) := continuous_const.mul (hg.line 0).continuous
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  obtain ⟨a,ha⟩ := hs t
  change 0 < σ * g (0,t) at ht
  rw [ha,← mul_assoc] at ht
  have h0 := pos_of_mul_pos_left ht (h.pos _).le
  have he : √(sectionSq g t) = σ * a := by
    rw [h.length ha,Real.sqrt_sq_eq_abs,← one_mul |a|,← hσ,← abs_mul,abs_of_pos h0]
  intro s
  rw [ha,invLength,he]
  have := h0.ne'
  have hs := left_ne_zero_of_mul this
  have ha' := right_ne_zero_of_mul this
  field_simp

lemma Frame.ordinary (h : Frame f R) (hf : SmoothRapid f) (hz : 0 < sectionSq f z) :
    NormalizedNear f R z := by
  apply (h.chart hf h.spans ?_).2
  obtain ⟨a,ha⟩ := h.spans z
  rw [h.length ha] at hz
  rw [ha]
  exact mul_ne_zero (by intro he; simp [he] at hz) (h.pos _).ne'

lemma Frame.atlas (h : Frame f R) (hf : SmoothRapid f) : Atlas R := by
  intro z
  by_cases hz : f (0,z) ≠ 0
  · exact ⟨f,hf,h.chart hf h.spans hz⟩
  obtain ⟨a,ha,hb⟩ := h.aligned z
  have h0 := (mul_eq_zero.mp ((ha 0).symm.trans (not_ne_iff.mp hz))).resolve_right (h.pos _).ne'
  obtain ⟨b,hb',hb⟩ := hb h0
  have hz' : divided f z (0,z) ≠ 0 := by
    rw [divided_center,hb]
    exact mul_ne_zero hb' (h.pos _).ne'
  have hs : Spans (divided f z) R := by
    intro t
    rcases eq_or_ne t z with rfl|hne
    · exact ⟨b,fun s => (divided_center _ _).trans (hb s)⟩
    obtain ⟨d,hd⟩ := h.spans t
    refine ⟨d / (t-z),fun s => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr hne),mul_comm,mul_divided z hf,
      hd,ha,h0,zero_mul,sub_zero]
  exact ⟨_,hf.divided z,h.chart (hf.divided z) hs hz'⟩

end Tangential.Deformation

