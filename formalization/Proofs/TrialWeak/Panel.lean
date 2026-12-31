module
public import Proofs.TrialWeak.Normal

/-! The certified gap on an entire panel, with strict slack for the half-strip level. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Certificate
variable {V : Line} {v : Panel} {δ j a t : ℝ}

lemma panel_cert (hv : IsUpper V) (h : v.Legal δ j a) (ht : |t| ≤ 1)
    {s : Finset ℕ} {r : ℕ → Idx} {u : Vec}
    (hc : Check s r v.left a (profile (v.W unit 0)) u) :
    Certified (v.k t) (δ + 1/10^7) (liftLine V - physical 1 (v.W unit t)) s r u := by
  have hb := h.bound ht 1
  have hw : 0 < (v.lo:ℝ) := by exact_mod_cast h.pos
  refine ⟨growth hv ((h.modes t).regular 1).continuous hb,
    exterior hv hb (by linarith only [h.small]),
    v.left,a,_,hc,pow_le_pow_left₀ (by positivity) (h.param ht).1 2,?_⟩
  intro p hp
  have hs : scaled (physical 1 (v.W unit t)) p = v.W unit t (p.1,π*p.2) :=
    (congrFun (scaled_pull _) p).trans (pull_phys one_pos hp _)
  have hh : |v.W unit t (p.1,π*p.2) - v.W unit 0 (p.1,π*p.2)| ≤
      Certificate.size 39 unit v.u.tail := Certificate.drift 39 h.dim unit ht _
  rw [profile,show scaled (liftLine V - physical 1 (v.W unit t)) p =
    V (9*p.1) - scaled (physical 1 (v.W unit t)) p from rfl,hs]
  linarith only [h.drift,(abs_le.mp hh).2,(abs_le.mp (Upper.approx hv hp.1)).2]

theorem trial_level (hv : IsUpper V) (h : v.Legal δ j a) (hc : Rect.Test v a)
    (ht : |t| ≤ 1) {x : GraphJet} (hx : Trials.value x = physical 1 (v.W unit t)) :
    δ < Trials.trialLevel V (v.k t) x 2 := by
  obtain ⟨_,_,_,hs⟩ := hc
  have hu := panel_cert hv h ht hs
  refine lt_of_lt_of_le (lt_add_of_pos_right δ (by norm_num : (0:ℝ)<1/10^7)) ?_
  rw [Trials.trialLevel,hx]
  have hh := hu.level_bound (hu.growth.tests _)
  unfold q density at hh
  simpa only [Pi.sub_apply,liftLine,mul_sub] using hh

end Tangential.TrialWeak
