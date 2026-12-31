module
public import Proofs.Small.Join

/-! The scalar chart is read on the same valley axis as the
global stress path. The common value at zero amplitude is the
line value because a crest cannot be a valley of another orbit. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Certificate.Chart Real Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {T : ℝ} {W : Field}

lemma ValleyPath.crest_gt (h : ValleyPath c F P) (hw : Cycle c W T) :
    c.lineValue < c.signal W 0 := by
  rcases lt_trichotomy c.lineValue (c.signal W 0) with he|he|he
  · exact he
  · have hs := h.lines.same_even hw.cell h.lines.positive_line hw.even (fun _ _ => rfl) he.symm
    have hn := hw.order
    rw [hs] at hn
    exact (lt_irrefl _ hn).elim
  have hp := h.lines.signal_pos hw.cell.1.1.continuous hw.cell.2.1 (a:=0) (fun _ => hw.cell.2.2 _)
  have hi : c.signal W 0 ∈ Ioo 0 c.lineValue := ⟨hp,he⟩
  have hy := h.solution _ hi
  have hs := h.lines.same_even hw.cell hy.cell hw.even hy.even (h.coordinate _ hi).symm
  have hl := hw.least
  rw [hs] at hl
  have hh := hl.unique hy.least
  have hn := hw.order
  rw [hs,hh] at hn
  exact (hy.order.asymm hn).elim

namespace Small
variable (b : Frame c tau) {t u : ℝ}
def trough (t : ℝ) := b.lines.sample π (angular b t)
def peak (t : ℝ) := b.lines.sample 0 (angular b t)

lemma trough_eq (ht : t ∈ seg) :
    trough b t = c.signal (field b t) (tau/k b t/2) := by
  change c.signal (angular b t) π = _
  rw [b.lines.signal_eq,b.lines.signal_eq]
  simp only [field,stretch_apply,half_angle b ht]

lemma peak_eq (t : ℝ) : peak b t = c.signal (field b t) 0 := by
  change c.signal (angular b t) 0 = _
  rw [b.lines.signal_eq,b.lines.signal_eq]
  simp only [field,stretch_apply,mul_zero]

lemma trough_cont : ContinuousOn (trough b) seg :=
  (b.lines.sample π).continuous.comp_continuousOn (angular_cont b)
lemma peak_cont : ContinuousOn (peak b) seg :=
  (b.lines.sample 0).continuous.comp_continuousOn (angular_cont b)

lemma trough_mem (ht : t ∈ seg) (hp : 0 < t) :
    trough b t ∈ Ioo 0 c.lineValue := by
  rw [trough_eq b ht]
  exact ((wave b ht hp).cycle b.lines).mem_interval b.lines

lemma trough_lip (ht : t ∈ seg) (hp : 0 < t) (hu : u ∈ seg) :
    |trough b t - trough b u| ≤ ‖b.lines.sample π‖*(4+2*(√t)⁻¹)*|t-u| := by
  rw [trough,trough,← map_sub,← Real.norm_eq_abs,mul_assoc]
  exact ((b.lines.sample π).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (angular_lip_at b ht hp hu) (norm_nonneg _))

lemma trough_zero : trough b 0 = c.lineValue := by
  have he : trough b 0 = peak b 0 := by
    have ha : Grade 1 (b.B (evenPart b 0)) := even_mem b start
    change c.signal (angular b 0) π = c.signal (angular b 0) 0
    rw [angular_eq,Real.sqrt_zero,zero_smul,add_zero]
    have hh := b.lines.signal_shift (b.B (evenPart b 0)) π 0
    rw [ha.half,one_smul,zero_add] at hh
    exact hh.symm
  obtain ⟨F,P,h⟩ := b.lines.valley_path
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (1/5) := Ioo_mem_nhdsGT (by norm_num)
  have hs : 𝓝[>] (0:ℝ) ≤ 𝓝[seg] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (hi.mono fun _ hx => Ioo_subset_Icc_self hx))
  apply le_antisymm (le_of_tendsto (((trough_cont b) 0 start).mono_left hs) ?_)
  · rw [he]
    refine ge_of_tendsto (((peak_cont b) 0 start).mono_left hs) ?_
    filter_upwards [hi] with t ht
    rw [peak_eq]
    exact (h.crest_gt ((wave b (Ioo_subset_Icc_self ht) ht.1).cycle b.lines)).le
  exact hi.mono fun _ ht => (trough_mem b (Ioo_subset_Icc_self ht) ht.1).2.le

lemma period_id (h : ValleyPath c F P) (ht : t ∈ seg) (hp : 0 < t) :
    P (trough b t) = tau/k b t := by
  rw [trough_eq b ht]
  exact (h.center ((wave b ht hp).cycle b.lines)).2

end Small
end Tangential
