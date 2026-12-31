module
public import Proofs.Repeat.Fold

/-! Pull back a rapid core function along a smooth fold. In the
upper comparison density the tangential slope factor is omitted. -/
@[expose] public noncomputable section
namespace Tangential.Repeat
open Filter MeasureTheory Set Rates
open scoped Topology ContDiff
variable {T L : ℝ} {f U : Field} {n : ℕ}

def pull (L : ℝ) (n : ℕ) (f : Field) : Field := fun x => f (x.1,fold L n x.2)
def pulled (L : ℝ) (n : ℕ) (f : Field) : Jet :=
  (pull L n f,pull L n (dx f),pull L n (dy f))

lemma pull_reg (hf : Core T f) (L : ℝ) (n : ℕ) : ContDiff ℝ ∞ (pull L n f) :=
  hf.smooth.comp (contDiff_fst.prodMk ((smooth L n).comp contDiff_snd))

lemma pull_decay (hf : NormalDecay f) (L : ℝ) (n : ℕ) : NormalDecay (pull L n f) := by
  refine ⟨hf.1.comp (continuous_fst.prodMk ((smooth L n).continuous.comp continuous_snd)),
    fun b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.2 _ hb
  exact ⟨C,hC,fun _ p => h () (p.1,fold L n p.2)⟩

lemma pull_dx (L : ℝ) (n : ℕ) (f : Field) : dx (pull L n f) = pull L n (dx f) := rfl

lemma pull_dy (hf : Core T f) (L : ℝ) (n : ℕ) (x : Pt) :
    dy (pull L n f) x = pull L n (dy f) x * deriv (fold L n) x.2 :=
  by
    have hh := slice_y hf.diff (x.1,fold L n x.2)
    have he := hh.comp x.2 (((smooth L n).differentiable (by simp)) x.2).hasDerivAt
    exact he.deriv

lemma pull_even (L : ℝ) (n : ℕ) (f : Field) : EvenZ (pull L n f) := by
  intro s z
  rw [pull,even]
  rfl

lemma pull_confined (hf : Core T f) (L : ℝ) (n : ℕ) :
    Confined (region (some L)) (pulled L n f) := by
  have hh := (pull_decay hf.decay L n).on_slab L
  refine ⟨⟨hh.l2,((pull_decay hf.first.decay L n).on_slab L).l2,
    ((pull_decay hf.second.decay L n).on_slab L).l2⟩,?_⟩
  simp only [pulled,pow_two]
  exact ((hh.mul hh.1).mul_left NormalBound.abs_fst).integrable

lemma pull_y_le (hl : 0 < L) (hf : Core T f) (n : ℕ) (x : Pt) :
    |dy (pull L n f) x| ≤ |pull L n (dy f) x| := by
  rw [pull_dy hf,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (slope hl n _)

lemma pull_form (hl : 0 < L) (hf : Core T f) (n : ℕ) :
    CellForm (some L) (jet (pull L n f)) := by
  have hh := pull_reg hf L n
  refine jet_form (hh.of_le (by simp)) ⟨hl,funext fun x => ?_⟩ ?_
  · simp only [shift,pull,periodic hl n x.2]
  have hc := pull_confined hf L n
  refine ⟨⟨hc.1.1,hc.1.2.1,hc.1.2.2.mono ?_ ?_⟩,hc.2⟩
  · exact (diff_dy (c2 hh)).continuous.aestronglyMeasurable
  filter_upwards with x
  simp only [jet,pulled,Real.norm_eq_abs]
  exact pull_y_le hl hf n x

lemma pull_energy (hl : 0 < L) (hf : Core T f) (hu : Matched U) (n : ℕ) :
    cellQ (some L) U (jet (pull L n f)) ≤ cellQ (some L) U (pulled L n f) := by
  refine integral_mono ((pull_form hl hf n).int_density hu)
    ((pull_confined hf L n).int_density hu) (fun x => ?_)
  simp only [pulled,jet,pull_dx,one_mul]
  exact add_le_add_left (add_le_add_right (sq_le_sq.mpr (pull_y_le hl hf n x)) _) _

lemma rapid_pull (hf : Core T f) (L : ℝ) : Rapid (fun n => pull L n f) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := hf.decay.2 _ hb
  exact ⟨C,hC,fun n x => h () (x.1,fold L n x.2)⟩

lemma pull_tends (hl : 0 < L) (hf : Core T f) (x : Pt) (hx : x ∈ slab (L/2)) :
    Tendsto (fun n => pull L n f x) atTop (𝓝 (f x)) :=
  (hf.smooth.continuous.tendsto x).comp (tendsto_const_nhds.prodMk_nhds (tends hl hx))

end Tangential.Repeat
