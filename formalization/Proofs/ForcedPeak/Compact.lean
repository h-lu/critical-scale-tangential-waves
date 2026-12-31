module
public import Proofs.ForcedPeak.Gradient

/-! Cartesian compactness with a bounded normalized error and conversion to the moving tube. -/
@[expose] public noncomputable section
namespace Tangential.ForcedPeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModePeak ModeDecay TubeMeasure ModeBounds Wall

variable {g : Geometry} {h c C a L K M D S t ε m y : ℝ}
  {f V : Field} {p q : Pt} {T : Line}

variable {b : ModePeak.Bounds L}

open ModeChart
variable {x : Pt} {A : ℝ} (P : Layer.Patch g)

variable {H Y Z J : Steps} {U W F G : Solutions} {X : ℕ → Pt}
open Wall.Blowup ModeWindow ModeCompact

namespace Control
variable (v : Control g h V f b y S)
include v

lemma cart_smooth : ContDiff ℝ 2 (cart P h y S f) :=
  Blowup.lens_smooth (c2 (v.smooth P)) _ _

lemma cart_bound (hn : Near g h D K) (hp : ‖p‖ ≤ K) :
    |cart P h y S f p| ≤ amplitude b D 0 0 ∧
      |lap (cart P h y S f) p| ≤ expense b D 0 * amplitude b D 0 0 := by
  have he : chart g h (y,0) = g.γ y := by simp [chart,Geometry.tube]
  have hi : dist (Blowup.move (g.γ y) h p) (chart g h (y,0)) ≤ h*K := by
    rw [he,Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos v.step.pos]
    exact mul_le_mul_of_nonneg_left hp v.step.pos.le
  rw [cart,Blowup.lens_lap (c2 (v.smooth P))]
  exact v.ball P hn (by simp; linarith [v.step.geo.tubular.1]) (A:=0) (by simp) hi
end Control

lemma limited (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n)) :
    Limited (ModeChart.sequence P H Y Z U) ∧ Limited (fun n => lap (ModeChart.sequence P H Y Z U n)) := by
  have hs (E : Set Pt) (hE : IsCompact E) :
      ∃ D > 0, ∀ᶠ n in atTop, ∀ p ∈ E,
        |ModeChart.sequence P H Y Z U n p| ≤ amplitude b D 0 0 ∧
        |lap (ModeChart.sequence P H Y Z U n) p| ≤ expense b D 0 * amplitude b D 0 0 := by
    obtain ⟨K,hK⟩ := hE.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨D,hD,he⟩ := near P.geo (show 0 < |K|+1 by positivity)
    refine ⟨D,hD,?_⟩
    filter_upwards [hH.eventually he] with n hn p hp
    exact (v n).cart_bound P hn ((hK p hp).trans ((le_abs_self _).trans (lt_add_one _).le))
  constructor <;> intro E hE <;> obtain ⟨D,hD,he⟩ := hs E hE
  · exact ⟨_,exp_pos _,he.mono fun n hn x hx => (hn x hx).1⟩
  exact ⟨_,mul_pos (expense_pos b hD 0) (exp_pos _),he.mono fun n hn x hx => (hn x hx).2⟩

theorem cart_compact (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, ModeCompact.First (ModeChart.sequence P H Y Z U ∘ φ) f := by
  obtain ⟨h₁,h₂⟩ := limited P hH v
  obtain ⟨φ,f,hφ,_,ht⟩ := Blowup.extract (fun n => (v n).cart_smooth P) h₁ h₂
  exact ⟨φ,hφ,f,ModeCompact.first (fun n => (v _).cart_smooth P)
    (h₁.subseq hφ.tendsto_atTop) (h₂.subseq hφ.tendsto_atTop) ht⟩

theorem transfer (d : TubeLimit.Center g H Y y)
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n))
    (h : First (ModeChart.sequence P H Y Z U) f) :
    First (viewed P H Y Z U) (f ∘ frame g y) := by
  have hs (n : ℕ) : Differentiable ℝ (ModeChart.sequence P H Y Z U n) :=
    ((v n).cart_smooth P).differentiable (by simp)
  have hf := h.regular.differentiable (by simp)
  refine ⟨h.regular.comp ((frame_smooth g y).of_le (by simp)),?_,?_,?_⟩
  · intro x X hx
    refine (h.value _ _ (offset_limit d hx)).congr fun n => ?_
    dsimp only [ModeChart.sequence,cart,viewed,lens,Function.comp_apply]
    rw [based g (d.pos _)]
    rfl
  · intro x X hx
    rw [normal_at hf]
    have hn := (d.geo.frame.normal_smooth.continuous.tendsto y).comp (location d hx.snd_nhds)
    refine (differential hs h (offset_limit d hx) hn).congr fun n => ?_
    dsimp only [viewed,ModeChart.sequence,Function.comp_apply]
    rw [(v n).derivatives P _ |>.1,cart_derivative P (d.pos n) ((v n).smooth P)]
  intro x X hx
  rw [tangent_at hf]
  have ht := ((contDiff_infty_iff_deriv.mp d.geo.smooth).2.continuous.tendsto y).comp
    (location d hx.snd_nhds)
  have he := (factor_limit d hx).mul (differential hs h (offset_limit d hx) ht)
  rw [one_mul] at he
  refine he.congr fun n => ?_
  dsimp only [viewed,ModeChart.sequence,Function.comp_apply]
  rw [(v n).derivatives P _ |>.2,cart_derivative P (d.pos n) ((v n).smooth P)]

theorem extract (d : TubeLimit.Center g H Y y)
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, First (viewed P H Y Z U ∘ φ) f := by
  obtain ⟨φ,hφ,f,hf⟩ := cart_compact P d.small v
  exact ⟨φ,hφ,_,transfer P (center_subseq d hφ) (W:=W ∘ φ) (U:=U ∘ φ) (Z:=Z ∘ φ)
    (fun n => v (φ n)) (f:=f) hf⟩

end Tangential.ForcedPeak
