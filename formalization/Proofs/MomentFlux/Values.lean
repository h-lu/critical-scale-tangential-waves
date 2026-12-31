module
public import Proofs.MomentFlux.Track

/-! Value and derivative convergence along convergent points of the fundamental interval. -/
@[expose] public noncomputable section
namespace Tangential.MomentFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize TubeMoment
open scoped RealInnerProductSpace

variable {h T t s C : ℝ} {m l d p q r : Line} {M L D : ℕ → Line} {Y : ℕ → ℝ}


lemma converge {x y : ℕ → ℝ} {a : ℝ}
    (hd : Tendsto (fun i => x i - y i) atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  simpa only [sub_add_cancel,zero_add] using hd.add hy

variable (k : Track T h M L D m l d)
include k

lemma Track.value (hY : ∀ i, Y i ∈ Icc 0 T) (ht : Tendsto Y atTop (𝓝 t)) :
    Tendsto (fun i => M i (Y i)) atTop (𝓝 (m t)) :=
  converge (k.samples hY) ((k.base.limit.smooth.continuous.tendsto _).comp ht)

lemma Track.derivative (hY : ∀ i, Y i ∈ Icc 0 T) (ht : Tendsto Y atTop (𝓝 t))
    (hl : Tendsto (fun i => L i (Y i)) atTop (𝓝 (l t))) :
    Tendsto (fun i => deriv (M i) (Y i)) atTop (𝓝 (deriv m t)) := by
  have hl' : Tendsto (fun i => (L i-l) (Y i)) atTop (𝓝 0) := by
    have hh := hl.sub ((k.speed.limit.smooth.continuous.tendsto _).comp ht)
    rw [sub_self] at hh
    exact hh
  have he := ((k.flux_samples hY).sub (hl'.const_mul h)).div_const (h^2)
  have hh := sq_pos_of_pos k.pos
  simp only [mul_zero,sub_zero,zero_div] at he
  apply converge _ ((k.base.limit.der.smooth.continuous.tendsto _).comp ht)
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [flux,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_der (k.base.terms i) k.base.limit,
    Function.comp_apply,Pi.sub_apply,add_sub_cancel_right,mul_div_cancel_left₀ _ hh.ne']

end Tangential.MomentFlux
