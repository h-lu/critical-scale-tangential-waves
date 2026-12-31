module
public import Proofs.PhaseTrace.Terms

/-! Exponential growth bounds for the leading upper profile along the deformed slopes. -/
@[expose] public noncomputable section
namespace Tangential.PhaseTrace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow PhaseMetric
open Wall.Expansion hiding Growth Data

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

variable {T S : ℝ → Field} {f : Field} {δ : ℝ}

def scaleW (g : Geometry) : Profile := PhaseScale.length g ∘ param
def scaled (g : Geometry) : Profile := scaleW g * normal
def top (g : Geometry) (c : Cells) : Profile := write (PhaseScale.upper g c)

lemma scale_smooth (hg : g.Admissible) (hp : p ∈ zone I) :
    ContDiffAt ℝ ∞ (PhaseScale.length g) p :=
  PhaseScale.length_smooth hg (hg.slope_pos hp.1 _)

lemma scale_bound (hg : g.Admissible) (I : ℝ) :
    Bounded (PhaseMetric.strip I) 0 (fun _ => scaleW g) :=
  periodic hg (fun _ hp => scale_smooth hg hp) (PhaseScale.length_period hg)

lemma scale_size (hg : g.Admissible) (I : ℝ) : ∃ B : ℝ, 0 < B ∧
    ∀ x ∈ wRange I, |scaled g x| ≤ B * |normal x| := by
  obtain ⟨B,hB,hb⟩ := bounded_point hg (I:=I) (fun _ hp => scale_smooth hg hp)
    (PhaseScale.length_period hg) 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
  refine ⟨B,hB,fun x hx => ?_⟩
  rw [scaled,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _ (param_mem hx)) (abs_nonneg _)

lemma scaled_bound (hg : g.Admissible) (I : ℝ) :
    Moderate (PhaseMetric.strip I) 0 (fun _ => scaled g) :=
  (scale_bound hg I).moderate.mul (position rfl)

lemma composed (hg : g.Admissible) {u : Line}
    (h : Rates.Higher Rates.Growth m (fun _ : Unit => liftLine u)) (I : ℝ) :
    Tier (PhaseMetric.strip I) (Growth (PhaseMetric.strip I) 0) m (fun _ => u ∘ scaled g) := by
  induction m generalizing u with
  | zero =>
    have hu : ContDiff ℝ ∞ u :=
      (h.base.1 ()).comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))
    obtain ⟨B,hB,hb⟩ := scale_size hg I
    obtain ⟨a,ha,C,hC,hf⟩ := h.base.2
    refine ⟨?_,a*B,mul_nonneg ha hB.le,C,hC,Eventually.of_forall fun t x hx => ?_⟩
    · filter_upwards [(scaled_bound hg I).reg] with t ht x hx
      exact hu.contDiffAt.comp _ (ht x hx)
    rw [PhaseBound.weight,pow_zero,mul_one,mul_assoc a]
    exact (hf () (scaled g x,0)).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb x hx) ha)) hC.le)
  | succ m ih =>
    refine ⟨ih h.1,fun v => ?_⟩
    have hd : Differentiable ℝ u :=
      (h.diff ()).comp (differentiable_id.prodMk (differentiable_const (c:=(0:ℝ))))
    have hh := (ih (u:=deriv u) h.2.1).product ((scaled_bound hg I).next v m)
      (R:=Growth (PhaseMetric.strip I) 0) Growth.mul
    refine hh.congr ?_
    filter_upwards [(scaled_bound hg I).reg.differentiable] with t ht x hx
    filter_upwards [ht x hx] with y hy
    have he := ((hd (scaled g y)).hasDerivAt.comp_hasFDerivAt y
      (f:=scaled g) hy.hasFDerivAt).fderiv
    simp only [Pi.mul_apply,PhaseBound.diff,he,smul_apply,smul_eq_mul,Function.comp_apply]

lemma leading (hg : g.Admissible) (hc : c.Lines) (I : ℝ) :
    Moderate (PhaseMetric.strip I) 0 (fun _ => top g c) := by
  have hh : Moderate (PhaseMetric.strip I) 0 (fun _ => c.upper ∘ scaled g) :=
    fun m => composed hg (Rates.upper Unit hc.isUpper m) I
  have h := (scale_bound hg I).moderate
  refine ((h.mul h).mul hh).congr (Eventually.of_forall fun t x _ =>
    Eventually.of_forall fun y => ?_)
  change scaleW g y * scaleW g y * c.upper (scaled g y) =
    scaleW g y ^ 2 * c.upper (scaled g y)
  rw [sq]

end Tangential.PhaseTrace
