module
public import Proofs.PairLimit.Pair

/-! Read the physical amplitude at the point where the normalized limit equals one. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

lemma coefficient (hf : Follows F f) (hp : f p = 1)
    (hk : ∀ x : Pt, Tendsto (fun n => Z n * F n x) atTop (𝓝 (v x))) :
    v p • f = v := by
  have h₁ := hf.point p
  rw [hp] at h₁
  have hz : Tendsto Z atTop (𝓝 (v p)) := by
    have hr := (hk p).div h₁ one_ne_zero
    rw [div_one] at hr
    refine hr.congr' ?_
    filter_upwards [h₁.eventually_ne one_ne_zero] with n hn
    exact mul_div_cancel_right₀ _ hn
  funext x
  exact tendsto_nhds_unique (hz.mul (hf.point x)) (hk x)

def amplitude (g : Geometry) (H : Steps) (F : Solutions) (Q : ℕ → Pt) (ρ : ℝ) : Steps :=
  fun n => ModePeak.height g (H n) (F n) (Q n) / ρ^2

variable (e : Scene g c A B H U (means g H U G) (diffs A H U G) R₀ ξ M b σ T Q K P y s W f)
include e

lemma physical (h₂ : LocalSmooth (TubeLimit.seen g A H (base Q) G) D₀) (p : Pt) :
    Tendsto (fun n => amplitude g H (diffs A H U G) Q (g.b c y) n *
      observed P (g.b c y) H (diffs A H U G) Q n p) atTop
      (𝓝 ((c.normalized W - c.normalized D₀) p)) := by
  have hx : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have h₁ := deficit_limit e.focus e.cell (g.b c y) hx
  have hv := deficit_limit e.focus h₂ (g.b c y) hx
  have hr := (h₁.sub hv).div_const ((g.b c y)^2)
  rw [units e.geo e.planar.1,units e.geo e.planar.1,← mul_sub,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 e.unit.ne')] at hr
  refine hr.congr' ?_
  filter_upwards [slot_mem e.focus (g.b c y) hx] with n hn
  have hne := abs_pos.mp (e.peaks n).peak.positive
  simp only [observed,waves,wave_eq P hn,amplitude,inverse,div_eq_mul_inv]
  rw [mul_right_comm,← mul_assoc (ModePeak.height ..),mul_inv_cancel₀ hne,one_mul]
  rfl

lemma multiple (h₂ : LocalSmooth (TubeLimit.seen g A H (base Q) G) D₀) :
    ∃ k : ℝ, k • f = c.normalized W - c.normalized D₀ :=
  ⟨_,coefficient e.first.value e.at_peak (physical e h₂)⟩

end Tangential.PairLimit
