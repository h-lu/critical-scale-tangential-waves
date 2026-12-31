module
public import Proofs.SectionJets.Inverse

/-! Uniform mixed derivatives at the central section control all derivatives of the squared normal mass. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {ι : Type*} {l : Filter ι} {F : ι → Field} {a : ℝ}

def decay (a : ℝ) (x : ι × ℝ) := exp (-a * |x.2|)
def column (F : ι → Field) (m : ℕ) (x : ι × ℝ) : Line := fun z => dx^[m] (F x.1) (x.2,z)

def EstimateAt (l : Filter ι) (a : ℝ) (F : ι → Field) :=
  ∀ i j, ∃ C > 0, ∀ᶠ n in l, ∀ s, |mixed (F n) i j (s,0)| ≤ C * exp (-a*|s|)

lemma column_reg (hr : ∀ n, SmoothRapid (F n)) (m : ℕ) :
    Regular (sections l) (column F m) :=
  Eventually.of_forall fun p => (((hr p.1).ix m).line p.2).contDiffAt

lemma EstimateAt.column_jets (h : EstimateAt l a F) (hr : ∀ n, SmoothRapid (F n)) (m k : ℕ) :
    Jets (sections l) k (decay a) (column F m) := by
  intro j _
  obtain ⟨C,hC,hb⟩ := h m j
  refine ⟨C,hC,sections_iff.mpr ?_⟩
  filter_upwards [hb] with n hn s
  simpa only [derivatives_commute (hr n).smooth,iter_y,decay] using! hn s

lemma EstimateAt.mass (h : EstimateAt l a F) (ha : 0 < a) (hr : ∀ n, SmoothRapid (F n)) (k : ℕ) :
    Jets l k 1 (fun n => sectionSq (F n)) := by
  have hj := h.column_jets hr 0 k
  have hh := hj.mul hj (column_reg hr 0) (column_reg hr 0)
  intro j hj
  obtain ⟨C,hC,hb⟩ := hh j hj
  let e : Line := fun s => exp (-(a+a)*|s|)
  have he : Integrable e := exp_abs_int (add_pos ha ha)
  refine ⟨C*(|∫ s, e s|+1),by positivity,?_⟩
  filter_upwards [sections_iff.mp hb] with n hn
  have hf := hr n
  rw [sectionSq,hf.square.integrated_iter,sectionInt,Pi.one_apply,mul_one]
  let g := fun s => (dy^[j] (F n*F n)) (s,0)
  have hg : Integrable g := (hf.square.iy j).decay.slice 0
  calc
    |∫ s, g s| ≤ ∫ s, |g s| := abs_integral_le_integral_abs
    _ ≤ ∫ s, C * e s := by
      refine integral_mono hg.abs (he.const_mul _) fun s => ?_
      rw [show e s = exp (-a*|s|)*exp (-a*|s|) by
        unfold e; rw [← exp_add]; congr 1; ring]
      unfold g
      rw [iter_y]
      exact hn s
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_add_one _).le) hC.le

end Tangential.SectionJets

