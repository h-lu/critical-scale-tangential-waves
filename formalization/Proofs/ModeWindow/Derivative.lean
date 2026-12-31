module
public import Proofs.ModeWindow.Offset

/-! Transport of first jet convergence to the moving normal and tangent frame. -/
@[expose] public noncomputable section
namespace Tangential.ModeWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeChart ModeCompact Wall Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L t s y S : ℝ} {p q x : Pt} {f V : Field}
  {H Y Z T : Steps} {U W F : Solutions} {X : ℕ → Pt} {b : ModePeak.Bounds L}

variable (P : Layer.Patch g)

lemma differential {Y : ℕ → Pt} (hs : ∀ n, Differentiable ℝ (F n)) (h : First F f)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 p)) :
    Tendsto (fun n => fderiv ℝ (F n) (X n) (Y n)) atTop (𝓝 (fderiv ℝ f x p)) := by
  simp only [gradient_apply (hs _ _),gradient_apply (h.regular.differentiable (by simp) x),
    grad,dot2]
  exact ((h.normal x X hx).mul hy.fst_nhds).add ((h.tangent x X hx).mul hy.snd_nhds)

lemma frame_smooth (g : Geometry) (y : ℝ) : ContDiff ℝ ∞ (frame g y) :=
  (contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)

lemma normal_at (hf : Differentiable ℝ f) (g : Geometry) (y : ℝ) (x : Pt) :
    dx (f ∘ frame g y) x = fderiv ℝ f (frame g y x) (g.normal y) := by
  have hd : HasDerivAt (fun s => frame g y (s,x.2)) (g.normal y) x.1 := by
    simpa only [frame,one_smul] using! ((hasDerivAt_id' x.1).smul_const (g.normal y)).const_add (x.2 • deriv g.γ y)
  exact ((hf _).hasFDerivAt.comp_hasDerivAt x.1 hd).deriv

lemma tangent_at (hf : Differentiable ℝ f) (g : Geometry) (y : ℝ) (x : Pt) :
    dy (f ∘ frame g y) x = fderiv ℝ f (frame g y x) (deriv g.γ y) := by
  have hd : HasDerivAt (fun t => frame g y (x.1,t)) (deriv g.γ y) x.2 := by
    simpa only [frame,one_smul] using! ((hasDerivAt_id' x.2).smul_const (deriv g.γ y)).add_const (x.1 • g.normal y)
  exact ((hf _).hasFDerivAt.comp_hasDerivAt x.2 hd).deriv

lemma cart_derivative (hh : 0 < h) (hs : ContDiff ℝ ∞ (localized P S f)) (y : ℝ) (p v : Pt) :
    fderiv ℝ (cart P h y S f) (offset g h y p) v =
      h * fderiv ℝ (localized P S f) (chart g h (ModeChart.pair h y p)) v := by
  have hd := hs.differentiable (by simp)
  rw [cart,gradient_apply ((lens_smooth hs _ _).differentiable (by simp) _),
    gradient_apply (hd _),grad,grad,lens_x hd,lens_y hd]
  simp only [dot2,Pi.smul_apply,smul_eq_mul,lens,Function.comp_apply,based g hh]
  ring

def viewed (P : Layer.Patch g) (H Y Z : Steps) (U : Solutions) : Solutions :=
  fun n => windowed P (H n) (Y n) (Z n) (U n)

theorem transfer (d : TubeLimit.Center g H Y y)
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n))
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

end Tangential.ModeWindow
