module
public import Proofs.SectionBlend.Line

/-! Uniformly spaced anchors on the fast cover, exactly periodic when the period is at least one. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

structure Mesh where
  w : ℝ
  lower : 1/2 ≤ w
  upper : w ≤ 1

namespace Mesh
variable (m : Mesh)

lemma pos : 0 < m.w := lt_of_lt_of_le (by norm_num) m.lower

def anchor (t : ℝ) := (⌊t/m.w⌋ : ℝ)*m.w

lemma interval (t : ℝ) : m.anchor t ≤ t ∧ t < m.anchor t + m.w := by
  have he := Int.floor_eq_iff.mp (show ⌊t/m.w⌋ = ⌊t/m.w⌋ from rfl)
  rw [le_div_iff₀ m.pos,div_lt_iff₀ m.pos,add_mul,one_mul] at he
  exact he

lemma pin {t y : ℝ} {i : ℤ} (he : y = i*m.w) (hl : y ≤ t) (hu : t < y+m.w) :
    m.anchor t = y := by
  have hi : ⌊t/m.w⌋ = i := by
    rw [Int.floor_eq_iff,le_div_iff₀ m.pos,div_lt_iff₀ m.pos,add_mul,one_mul,← he]
    exact ⟨hl,hu⟩
  rw [anchor,hi,← he]

lemma right {t s : ℝ} (hl : m.anchor t ≤ s) (hu : s < m.anchor t+m.w) :
    m.anchor s = m.anchor t := m.pin rfl hl hu

lemma left {t s : ℝ} (hl : m.anchor t-m.w ≤ s) (hu : s < m.anchor t) :
    m.anchor s = m.anchor t-m.w := by
  apply m.pin (i:=⌊t/m.w⌋-1) _ hl (by simpa only [sub_add_cancel] using hu)
  simp only [anchor,Int.cast_sub,Int.cast_one,sub_mul,one_mul]

lemma translate {L : ℝ} {i : ℤ} (he : L = i*m.w) (t : ℝ) :
    m.anchor (t+L) = m.anchor t+L := by
  obtain ⟨hl,hu⟩ := m.interval t
  apply m.pin (i:=⌊t/m.w⌋+i) _ (by linarith) (by linarith)
  simp only [anchor,he,Int.cast_add,add_mul]

lemma exists_period (L : ℝ) : ∃ m : Mesh, 1 ≤ L → ∃ i : ℤ, L = (i:ℝ)*m.w := by
  by_cases hl : 1 ≤ L
  · have hh := Int.le_ceil L
    have hp : (0:ℝ) < ⌈L⌉ := lt_of_lt_of_le (by linarith) hh
    have hx : 1/2 ≤ L/⌈L⌉ := by
      rw [le_div_iff₀ hp]
      linarith [Int.ceil_lt_add_one L]
    refine ⟨⟨L/⌈L⌉,hx,(div_le_one hp).mpr hh⟩,fun _ => ⟨⌈L⌉,?_⟩⟩
    exact (mul_div_cancel₀ L hp.ne').symm
  exact ⟨⟨1,by norm_num,le_rfl⟩,fun h => (hl h).elim⟩

def choose (L : ℝ) := (exists_period L).choose

lemma closes {L : ℝ} (h : 1 ≤ L) : ∃ i : ℤ, L = (i:ℝ)*(choose L).w :=
  (exists_period L).choose_spec h

end Mesh

end Tangential.SectionBlend
