module
public import Proofs.SelectCell.Spot

/-! The metric, its slow variation, and the scaled physical residual at moving sections. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

namespace Zoom
variable (w : Zoom d B L U Y y W)
include w

lemma flat (t s : ℝ) :
    Tendsto (fun n => metric d (L n) (atSpot L Y t s n)) atTop (𝓝 1) ∧
    Tendsto (fun n => dx (metric d (L n)) (atSpot L Y t s n) / L n) atTop (𝓝 0) ∧
    Tendsto (fun n => dy (metric d (L n)) (atSpot L Y t s n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := deviations d
  obtain ⟨K,hK,hk⟩ := tangential_metric d
  have ht (a : ℝ) : Tendsto (fun n => a * √(L n)) atTop (𝓝 0) := by
    simpa using w.shrink.const_mul a
  have he := w.seq.1.eventually d.valid
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ (ht C)),squeeze_zero_norm' ?_ (ht K),squeeze_zero_norm' ?_ (ht C)⟩
  · filter_upwards [he] with n hn
    rw [Real.dist_eq]
    exact (hc _ hn _).1
  · filter_upwards [he] with n hn
    rw [Real.norm_eq_abs]
    exact hk _ hn _
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs]
  exact (hc _ hn _).2.2

lemma momentum_limit (t s : ℝ) :
    Tendsto (sample A L U Y (fun h f => momentum (metric d h) (value d h f)) t s)
      atTop (𝓝 (scale g y ^ 3 * dy W (cellPoint g y t s))) := by
  simpa only [div_one] using! (w.speed t s).1.div (w.flat t s).1 one_ne_zero

lemma vanishing (t s : ℝ) :
    Tendsto (sample A L U Y (error d) t s) atTop (𝓝 0) ∧
    Tendsto (fun n => sample A L U Y (error d) t s n / L n) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := errors d w.loc w.pos
  have ht : Tendsto (fun n => C*L n) atTop (𝓝 0) := by simpa using w.zero.const_mul C
  refine ⟨squeeze_zero_norm' ?_ ht,squeeze_zero_norm' ?_ ht⟩
  · filter_upwards [w.seq.1.eventually hc,bound_data w.seq] with n hn hf
    rw [Real.norm_eq_abs]
    exact (hn _ hf _).1
  filter_upwards [w.seq.1.eventually hc,bound_data w.seq] with n hn hf
  rw [Real.norm_eq_abs]
  exact (hn _ hf _).2

end Zoom

end Tangential.SelectCell
