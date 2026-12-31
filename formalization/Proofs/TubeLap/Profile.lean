module
public import Proofs.TubeLap.Product

/-! Smooth periodic profiles supported in the inner normal band. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

open ReflectLift Reflection

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

variable {r R : Field} {q : Line}

structure Profile (g : Geometry) (h : ℝ) (r : Field) : Prop extends Tab h g r where
  smooth : ContDiff ℝ ∞ r

lemma base (b : Setup g h R) : Profile g h R :=
  ⟨⟨fun s y => b.input.2.2.2.1 y s,fun _ hp => zero_off b hp⟩,b.input.2.1⟩

namespace Profile
variable (hr : Profile g h r)
include hr

lemma diff : Differentiable ℝ r := hr.smooth.differentiable (by simp)

lemma near (hp : p.2 ∉ band h) : r =ᶠ[𝓝 p] 0 := by
  filter_upwards [continuous_snd.continuousAt
    (isClosed_Icc.isOpen_compl.mem_nhds hp)] with z hz
  exact hr.zero z hz

lemma x : Profile g h (dx r) := by
  refine ⟨⟨fun s => (hr.periodic s).deriv,fun p hp => ?_⟩,dx_smooth hr.smooth⟩
  exact ((dx_congr (hr.near hp)).eq_of_nhds).trans (congrFun dx_zero p)

lemma y' : Profile g h (dy r) := by
  refine ⟨⟨fun s y => ?_,fun p hp => ?_⟩,dy_smooth hr.smooth⟩
  · change deriv (fun t => r (y+g.ell,t)) s = deriv (fun t => r (y,t)) s
    rw [show (fun t => r (y+g.ell,t)) = fun t => r (y,t) from funext fun t => hr.periodic t y]
  exact ((dy_congr (hr.near hp)).eq_of_nhds).trans (congrFun dy_zero p)

lemma sub (hf : Profile g h f) : Profile g h (r-f) := by
  refine ⟨⟨fun s y => ?_,fun p hp => ?_⟩,hr.smooth.sub hf.smooth⟩
  · exact congrArg₂ (· - ·) (hr.periodic s y) (hf.periodic s y)
  rw [Pi.sub_apply,hr.zero p hp,hf.zero p hp,sub_zero]

lemma smul (a : ℝ) : Profile g h (a • r) := by
  refine ⟨⟨fun s y => ?_,fun p hp => ?_⟩,contDiff_const.smul hr.smooth⟩
  · exact congrArg (a * ·) (hr.periodic s y)
  rw [Pi.smul_apply,hr.zero p hp,smul_zero]

lemma times (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q g.ell) :
    Profile g h (liftLine q * r) := by
  refine ⟨⟨fun s y => ?_,fun p hn => ?_⟩,(hq.comp contDiff_fst).mul hr.smooth⟩
  · exact congrArg₂ (· * ·) (hp y) (hr.periodic s y)
  rw [Pi.mul_apply,hr.zero p hn,mul_zero]

lemma physical (b : Setup g h R) : testOn g.Ω (extend g h r) :=
  test b.toTube hr.toTab b.input.1 hr.smooth

lemma pull (b : Setup g h R) (hp : p ∈ cover g h) :
    g.tubeField h (extend g h r) p = r p :=
  on_tube b.toTube hr.toTab hp

end Profile

end Tangential.TubeLap
