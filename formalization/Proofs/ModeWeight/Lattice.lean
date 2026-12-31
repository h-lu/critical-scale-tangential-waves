module
public import Proofs.ModeWeight.Sample

/-! Sampling on a mesh of size h squared gives a measurable density with the same moving limits. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeLimit SectionJets SectionSample SmoothLimit ModePeak

variable {c : Cells} {g : Geometry} {σ τ : Line} {A : ℝ → Field}
  {h y z a t L η : ℝ} {H Y D : Steps} {N : ℕ → ℕ}
  {F U : Solutions} {f r W R : Field}

def node (h y : ℝ) := (⌊y/h^2⌋ : ℝ)*h^2

lemma gap (hp : 0 < h) (y : ℝ) : |node h y - y| ≤ h^2 := by
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hp)).mp (Int.floor_le (y/h^2))
  have h₂ := (div_lt_iff₀ (sq_pos_of_pos hp)).mp (Int.lt_floor_add_one (y/h^2))
  rw [node,abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [h₂]

def step (hc : c.Planar) (g : Geometry) (σ : Line) (A : ℝ → Field)
    (n : ℕ) (h : ℝ) (u : Field) : Line := density hc g σ A n h u ∘ node h

lemma meas (hc : c.Planar) (g : Geometry) (σ : Line) (A : ℝ → Field)
    (n : ℕ) (h : ℝ) (u : Field) : Measurable (step hc g σ A n h u) :=
  (measurable_of_countable (fun k : ℤ => density hc g σ A n h u ((k:ℝ)*h^2))).comp
    ((measurable_id'.div_const (h^2)).floor)

def delta (H Y : Steps) (t : ℝ) (n : ℕ) :=
  (node (H n) (Y n+H n*t)-Y n)/H n

lemma delta_limit (d : Center g H Y y) (t : ℝ) : Tendsto (delta H Y t) atTop (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) d.zero
  have hn := d.pos n
  rw [delta,Real.norm_eq_abs,div_sub' hn.ne',abs_div,abs_of_pos hn,
    div_le_iff₀ hn,sub_sub,← sq]
  exact gap hn _

lemma step_limit (hc : c.Planar) (hσ : Rate c σ) (d : Center g H Y y)
    (hn : Tendsto N atTop atTop)
    (h : LocalSmooth (seen g A H Y U) W) (hw : Matched (c.U W)) (t : ℝ) :
    Tendsto (fun n => step hc g σ A (N n) (H n) (U n) (Y n+H n*t))
      atTop (𝓝 (g.b c y * σ (c.stress W 0))) := by
  have hd := delta_limit d t
  have h₁ := translated d.geo d.zero d.center hd (across h)
  obtain ⟨r,hp⟩ := pick hc hw
  have h₂ := density_limit hc hσ d.geo hn (moved d.zero d.center hd) h₁
    ((hp.shift hc.1 _).matched hc.1)
  rw [shift_stress hc.1 hw] at h₂
  refine h₂.congr fun n => ?_
  simp only [step,Function.comp_apply,Pi.add_apply,Pi.mul_apply,delta,
    mul_div_cancel₀ _ (d.pos n).ne',add_sub_cancel]

end Tangential.ModeWeight
