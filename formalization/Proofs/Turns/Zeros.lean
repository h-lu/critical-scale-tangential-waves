module
public import Proofs.Turns.Direction

/-! The half-turn count is exactly the number of zeros on the half-open period. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


variable {u : ℝ → ℂ}

lemma Lift.levels (hu : Lift (data h f) u) (x : ℝ) :
    f x = 0 ↔ ∃ k : ℤ, phase u x = k := by
  rw [hu.vanish,Real.sin_eq_zero_iff]
  exact exists_congr fun k => by rw [phase,div_eq_iff pi_pos.ne',eq_comm]

lemma Lift.cross (hu : Lift (data h f) u) (hh : 0 < h)
    (hf : Differentiable ℝ f) (hn : ∀ x, data h f x ≠ 0) (k : ℤ) :
    Cross (phase u) k := by
  intro x hx
  have he := (hu.levels x).mpr ⟨k,hx⟩
  have ht : Tendsto (fun y => (u y).im-(u x).im) (𝓝[≠] x) (𝓝 0) := by
    have hv := ((Complex.continuous_im.comp hu.cont).tendsto x).sub_const (u x).im
    simp only [Function.comp_apply,sub_self] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  filter_upwards [secant hh hf (hn x) he,
    ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with y hy hb
  rw [hu.sine he y,mul_left_comm] at hy
  rw [phase,phase,← sub_div]
  exact Turns.sine hb (pos_of_mul_pos_right hy (by positivity))

lemma Loop.increment (hx : Loop L X) (hu : Lift X u) :
    ∃ k : ℤ, phase u L = phase u 0 + ↑(2*k : ℤ) := by
  have he : Complex.exp (u L) = Complex.exp (u 0) := by
    rw [hu.val,hu.val,show X L = X 0 by simpa using hx.per 0]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨k,?_⟩
  simp [phase,hk]
  field_simp

lemma count (hL : 0 < L) (hh : 0 < h) (hf : Differentiable ℝ f)
    (hX : Loop L (data h f)) :
    Exactly (zeros L f) (turns L (data h f)) ∧ Even (turns L (data h f)) := by
  obtain ⟨u,hu⟩ := hX.exists_lift
  have e : Counts f (phase u) := ⟨(Complex.continuous_im.comp hu.cont).div_const _,
    hu.levels,hu.cross hh hf hX.nz⟩
  obtain ⟨k,hk⟩ := hX.increment hu
  rw [hX.count hu,Complex.sub_im,sub_div]
  change Exactly _ ⌊phase u L - phase u 0⌋.toNat ∧ Even ⌊phase u L - phase u 0⌋.toNat
  rw [hk,add_sub_cancel_left,Int.floor_intCast]
  refine ⟨e.count hL hk,⟨k.toNat,?_⟩⟩
  omega

lemma Loop.data_of (hp : Function.Periodic f L) (hf : ContDiff ℝ 1 f)
    (hn : ∀ x, data h f x ≠ 0) : Loop L (data h f) :=
  ⟨hf.continuous.prodMk (continuous_const.mul (hf.continuous_deriv le_rfl)),
    fun x => by
      rw [data,data,hp x,← deriv_comp_add_const f L x,show (fun x => f (x+L)) = f from funext hp],hn⟩

end Tangential.Turns
