module
public import Proofs.AxisLimit.Span

/-! Limits of positive unit sections and their derivatives from a separable pair of traces. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

def Limits (R : ℕ → Field) (φ : Line) :=
  Tendsto (fun n => size (R n - liftLine φ) 0) atTop (𝓝 0) ∧
    Tendsto (fun n => size (dy (R n)) 0) atTop (𝓝 0)

structure Mode (φ : Line) : Prop where
  decay : NormalDecay (liftLine φ)
  pos : ∀ s, 0 < φ s
  unit : (∫ s, φ s^2) = 1

variable {R g : ℕ → Field} {φ : Line} {a b : ℝ}

lemma Mode.trace (h : Mode φ) : Trace (fun _ => liftLine φ) φ := by
  obtain ⟨C,hC,hb⟩ := h.decay.2 1 one_pos
  exact ⟨fun _ => h.decay.1,fun _ => tendsto_const_nhds,C,hC,
    Eventually.of_forall fun _ s => hb () (s,0)⟩

lemma Mode.recover (h : Mode φ) (ha : a ≠ 0) (hc : ∀ n, Continuous (R n))
    (hg : Trace g (a • φ)) (he : ∀ᶠ n in atTop, Axis (g n) (R n)) : Trace R φ := by
  have ht := hg.mode h.unit
  have hp : 0 < |a| := abs_pos.mpr ha
  have hs := ht.eventually (lt_mem_nhds (half_lt_self hp))
  refine ⟨hc,fun s => ?_,?_⟩
  · have hl := (hg.val s).abs.div ht hp.ne'
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (h.pos _),
      mul_div_cancel_left₀ _ hp.ne'] at hl
    apply hl.congr'
    filter_upwards [he,hs] with n hn hh
    rw [Pi.div_apply,hn.abs_eq,mul_div_cancel_left₀ _ (lt_trans (half_pos hp) hh).ne']
  obtain ⟨C,hC,hb⟩ := hg.bound
  refine ⟨C/(|a|/2),by positivity,?_⟩
  filter_upwards [he,hs,hb] with n hn hh hk s
  rw [abs_of_pos (hn.pos _),div_mul_eq_mul_div,le_div_iff₀ (half_pos hp),mul_comm]
  exact (mul_le_mul_of_nonneg_right hh.le (hn.pos _).le).trans
    ((hn.abs_eq s 0).symm.trans_le (hk _))

theorem Mode.limits (h : Mode φ) (ha : a ≠ 0) (hc : ∀ n, Continuous (R n))
    (hg : Trace g (a • φ)) (hd : Trace (fun n => dy (g n)) (b • φ))
    (he : ∀ᶠ n in atTop, Axis (g n) (R n)) : Limits R φ := by
  have hx := (h.recover ha hc hg he).sub h.trace
  rw [sub_self] at hx
  have hy := hd.sub (hg.smul (b/a))
  rw [smul_smul,div_mul_cancel₀ _ ha,sub_self] at hy
  have ht := hg.mode h.unit
  have hp := abs_pos.mpr ha
  have hu := hy.zero.div ht hp.ne'
  rw [zero_div] at hu
  refine ⟨hx.zero,squeeze_zero' (Eventually.of_forall fun _ => size_nonneg _ _) ?_ hu⟩
  filter_upwards [he,ht.eventually (lt_mem_nhds hp)] with n hn hp'
  rw [Pi.div_apply,le_div_iff₀ hp',mul_comm]
  exact hn.normal _ _

end Tangential.AxisLimit

