module
public import Proofs.Direction.Section

/-! Control of the differentiated squared length at a prescribed section scale. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def Scaled (S : Set ℝ) (B : Line) (f : Field) :=
  ∀ i j, ∃ C : ℝ, 0 < C ∧ ∀ s z, z ∈ S →
    |mixed f i j (s,z)| ≤ C * (B z * exp (-1 * |s|))

def DecayOn (S : Set ℝ) (f : Field) :=
  ∀ i j, ∃ C : ℝ, 0 < C ∧ ∀ s z, z ∈ S →
    |mixed f i j (s,z)| ≤ C * exp (-1 * |s|)

variable {S : Set ℝ} {B : Line} {f : Field}

lemma SmoothRapid.scaled (h : SmoothRapid f) (S : Set ℝ) : Scaled S (fun _ => 1) f := by
  intro i j
  obtain ⟨C,hC,b⟩ := (h (i+j)).mixed 1 one_pos
  refine ⟨C,hC,fun s z _ => ?_⟩
  rw [one_mul]
  exact b () (s,z)

lemma Scaled.horizontal (h : Scaled S B f) (hf : SmoothRapid f) (i n : ℕ) :
    JetBound n S (fun s z => B z * exp (-1 * |s|)) (fun s z => dx^[i] f (s,z)) := by
  intro j _
  obtain ⟨C,hC,b⟩ := h i j
  refine ⟨C,hC,fun s z hz => ?_⟩
  simpa only [derivatives_commute hf.smooth,iter_y] using b s z hz

lemma Scaled.integrated (h : Scaled S B f) (hf : SmoothRapid f) (n : ℕ) :
    JetBound n S (fun _ z => B z ^ 2) (fun _ => sectionSq f) := by
  have hb := h.horizontal hf 0 n
  have d (s z : ℝ) (_ : z ∈ S) : ContDiffAt ℝ ∞ (fun t => f (s,t)) z :=
    (hf.line s).contDiffAt
  have h2 := hb.mul hb d d
  intro j hj
  obtain ⟨C,hC,hb'⟩ := h2 j hj
  let e := fun s : ℝ => exp (-2 * |s|)
  have he : Integrable e := exp_abs_int (by norm_num : (0:ℝ) < 2)
  refine ⟨C * (|(∫ s, e s)| + 1),by positivity,fun _ z hz => ?_⟩
  rw [sectionSq,hf.square.integrated_iter,sectionInt]
  let g := fun s => (dy^[j] (f*f)) (s,z)
  have hg : Integrable g := (hf.square.iy j).decay.slice z
  calc
    |∫ s, g s| ≤ ∫ s, |g s| := abs_integral_le_integral_abs
    _ ≤ ∫ s, (C * B z ^ 2) * e s := by
      apply integral_mono hg.abs (he.const_mul _)
      intro s
      have a := hb' s z hz
      change |(dy^[j] (f*f)) (s,z)| ≤ _
      rw [iter_y]
      apply a.trans_eq
      simp only [e]
      rw [show (-2:ℝ) * |s| = (-1)*|s| + (-1)*|s| by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [integral_const_mul,mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (le_add_of_nonneg_right zero_le_one)) hC.le) (sq_nonneg _)

end Tangential.Deformation

