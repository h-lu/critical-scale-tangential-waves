module
public import Proofs.PowerSelect.Marginal
public import Proofs.Automatic.Equation

/-! Shifted physical density and control of the exterior mass by the confining wall. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

def energy (g : Geometry) (h : ℝ) (u : Field) (k : ℝ) (f : Field) (x : Pt) :=
  h^2 * (dx f x ^ 2 + dy f x ^ 2) + (g.potential h u x + k) * f x ^ 2

lemma energy_cont (hg : g.Admissible) (hu : g.Solution h u)
    (hf : ContDiffOn ℝ ∞ f g.closed) : ContinuousOn (energy g h u k f) g.Ω := by
  obtain ⟨hx,hy⟩ := coord_smooth hg.isOpen (hf.mono subset_closure)
  exact (continuousOn_const.mul ((hx.continuousOn.pow 2).add (hy.continuousOn.pow 2))).add
    ((((hu.potential_smooth hg).continuousOn.mono subset_closure).add continuousOn_const).mul
      ((hf.continuousOn.mono subset_closure).pow 2))

lemma energy_integral (hg : g.Admissible) (hu : g.Solution h u)
    (hf : ContDiffOn ℝ ∞ f g.closed) (k : ℝ) :
    IntegrableOn (energy g h u k f) g.Ω ∧
    ∫ x in g.Ω, energy g h u k f x = g.Q h u (jet f) + k * sqMass g.Ω f := by
  have hv := Automatic.smooth_form (domain hg) hf
  have hi : IntegrableOn (fun p => g.potential h u p * f p ^ 2) g.Ω :=
    ((((hu.potential_smooth hg).continuousOn.mul (hf.continuousOn.pow 2)).integrableOn_compact (domain hg).compact).mono_set subset_closure)
  have hj : IntegrableOn (fun p => h^2 * (dx f p ^ 2 + dy f p ^ 2)) g.Ω :=
    (hv.2.2.1.integrable_sq.add hv.2.2.2.integrable_sq).const_mul _
  have he : energy g h u k f = fun p =>
      (h^2 * (dx f p ^ 2 + dy f p ^ 2) + g.potential h u p * f p ^ 2) + k * f p ^ 2 := by
    funext p
    rw [energy,add_mul,add_assoc]
  rw [he]
  have hb : Integrable (fun p => k * f p ^ 2) (μ g.Ω) := hv.2.1.integrable_sq.const_mul _
  refine ⟨(hj.add hi).add hb,?_⟩
  have hq : Integrable (fun p => h^2 * (dx f p ^ 2 + dy f p ^ 2) +
      g.potential h u p * f p ^ 2) (μ g.Ω) := hj.add hi
  rw [integral_add hq hb,integral_const_mul]
  rfl

def Confining (g : Geometry) (h : ℝ) (u : Field) (k t : ℝ) :=
  ∀ x ∈ g.Ω, 1 + t * g.distCurve x / h ≤ g.potential h u x + k

lemma wall (hw : ModeDecay.Walls g h (TubeWeak.pot g h u 0) t C) :
    Confining g h u (C+1) t := by
  intro x hx
  have he := hw.lower x hx
  rw [TubeWeak.pot,sub_zero] at he
  linarith only [he]

lemma lower_density (hw : Confining g h u k t) (f : Field) (x : Pt) (hx : x ∈ g.Ω) :
    h^2 * (dx f x ^ 2 + dy f x ^ 2) + (1 + t * g.distCurve x / h) * f x ^ 2 ≤
      energy g h u k f x :=
  add_le_add_right (mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg _)) _

lemma energy_nonneg (hg : g.Admissible) (hh : 0 < h) (ht : 0 < t)
    (hw : Confining g h u k t) (f : Field) (x : Pt) (hx : x ∈ g.Ω) :
    0 ≤ energy g h u k f x := by
  have := hg.frame.distance_nonneg x
  exact le_trans (by positivity) (lower_density hw f x hx)

lemma subset_bound {S : Set Pt} (hs : S ⊆ g.Ω) (hg : g.Admissible) (hu : g.Solution h u)
    (ht : 0 < t) (hw : Confining g h u k t) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hc : Controlled g h u k d f) : (∫ x in S, energy g h u k f x) ≤ d := by
  obtain ⟨hi,he⟩ := energy_integral hg hu hf k
  refine (setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ hx => hs hx)).trans
    (he.trans_le hc)
  filter_upwards [ae_restrict_mem hg.isOpen.measurableSet] with x hx using
    energy_nonneg hg hu.1 ht hw f x hx

end Tangential.PowerSelect
