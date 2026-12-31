module
public import Proofs.ModeChart.Tail

/-! Convergence of moving Cartesian offsets to the oriented normal and tangent frame. -/
@[expose] public noncomputable section
namespace Tangential.ModeWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeChart ModeCompact Wall Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L t s y S : ℝ} {p q x : Pt} {f V : Field}
  {H Y Z T : Steps} {U W F : Solutions} {X : ℕ → Pt} {b : ModePeak.Bounds L}

lemma increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hf : ContDiff ℝ ∞ γ) (hy : Tendsto Y atTop (𝓝 y))
    (hH : Tendsto H atTop (𝓝 0)) (hh : ∀ n, 0 < H n) (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => (H n)⁻¹ • (γ (Y n + H n*T n) - γ (Y n))) atTop (𝓝 (t • deriv γ y)) := by
  have he : Tendsto (fun n => Y n + H n*T n) atTop (𝓝 y) := by
    simpa using hy.add (hH.mul ht)
  have hd := (hf.contDiffAt.hasStrictDerivAt ((hf.differentiable (by simp)) y).hasDerivAt
    (by simp)).hasStrictFDerivAt.isLittleO.comp_tendsto (he.prodMk_nhds hy)
  have hu := (Asymptotics.isBigO_refl (fun n => (H n)⁻¹) atTop).smul_isLittleO hd
  simp only [Function.comp_apply,add_sub_cancel_left,ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,inv_mul_cancel_left₀ (hh _).ne'] at hu
  have hv := (hu.tendsto_zero_of_tendsto ht).add (ht.smul (tendsto_const_nhds (x:=deriv γ y)))
  rw [zero_add] at hv
  refine hv.congr fun n => ?_
  rw [smul_sub,smul_smul,inv_mul_cancel_left₀ (hh _).ne',sub_add_cancel]

def frame (g : Geometry) (y : ℝ) (p : Pt) : Pt := p.2 • deriv g.γ y + p.1 • g.normal y

def offset (g : Geometry) (h y : ℝ) (p : Pt) : Pt :=
  h⁻¹ • (chart g h (ModeChart.pair h y p) - g.γ y)

lemma based (g : Geometry) (hh : 0 < h) (y : ℝ) (p : Pt) :
    Blowup.move (g.γ y) h (offset g h y p) = chart g h (ModeChart.pair h y p) := by
  rw [offset,Blowup.move,smul_inv_smul₀ hh.ne']; abel

variable (d : TubeLimit.Center g H Y y)
include d

lemma location (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => Y n + H n*T n) atTop (𝓝 y) := by
  simpa using d.center.add (d.zero.mul ht)

lemma factor_limit (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => TubeMeasure.factor g (H n) (ModeChart.pair (H n) (Y n) (X n))) atTop (𝓝 1) := by
  have hc := (d.geo.frame.curvature_cont.tendsto y).comp (location d hx.snd_nhds)
  simpa using! (tendsto_const_nhds (x:=(1:ℝ))).add ((hc.mul d.zero).mul hx.fst_nhds)

lemma offset_limit (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => offset g (H n) (Y n) (X n)) atTop (𝓝 (frame g y x)) := by
  have h₁ := increment d.geo.smooth d.center d.zero d.pos hx.snd_nhds
  have h₂ := (d.geo.frame.normal_smooth.continuous.tendsto y).comp (location d hx.snd_nhds)
  refine (h₁.add (hx.fst_nhds.smul h₂)).congr fun n => ?_
  simp only [Function.comp_apply,offset,chart,ModeChart.pair,tube,add_sub_right_comm,
    ← smul_smul,smul_add,inv_smul_smul₀ (d.pos _).ne']

end Tangential.ModeWindow
