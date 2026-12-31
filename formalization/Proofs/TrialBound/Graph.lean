module
public import Proofs.TrialBound.Equation
public import Proofs.Wall.Weak

/-! Twice continuously differentiable extensions supported between the two cut lines belong to the weak graph domain. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PeriodLaw
variable {f X Y : Field} {V : Line}

def Outside (f : Field) := ∀ p : Pt, 9 < |p.1| → f p = 0

lemma Outside.dx_out (h : Outside f) : Outside (dx f) := by
  intro p hp
  have he : (fun s => f (s,p.2)) =ᶠ[𝓝 p.1] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    exact h (s,p.2) hs
  exact he.deriv_eq.trans (deriv_const _ _)

lemma Outside.dy_out (h : Outside f) : Outside (dy f) := by
  intro p hp
  have he : (fun z => f (p.1,z)) = fun _ => (0:ℝ) := funext fun z => h (p.1,z) hp
  rw [dy,he,deriv_const]

lemma jet_test (hf : ContDiff ℝ 1 f) (hp : Period f tau) (he : Outside f) :
    WeakJet univ (jet f) ∧ PeriodJet tau (jet f) ∧ SquareJet (slab tau) (jet f) :=
  ⟨Wall.smooth_weak isOpen_univ hf.contDiffOn,
    ⟨hp,hp.dx,hp.dy (hf.differentiable (by decide))⟩,
    slab_mem hf.continuous he tau,
    slab_mem (contDiff_dx (m:=0) hf (by decide)).continuous he.dx_out tau,
    slab_mem (contDiff_dy (m:=0) hf (by decide)).continuous he.dy_out tau⟩

theorem graph_domain (hf : ContDiff ℝ 2 f) (hp : Period f tau) (he : Outside f) :
    GraphDomain (graphJet f) := by
  refine ⟨fun j hj => ?_,slab_mem (continuous_fst.mul hf.continuous) ?_ tau⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    rcases hj with rfl|rfl|rfl
    · exact jet_test (hf.of_le (by decide)) hp he
    · have h : secondS (graphJet f) = jet (dx f) := by
        simp only [graphJet,secondS,jet,commute hf]
      rw [h]
      exact jet_test (contDiff_dx hf (by decide)) hp.dx he.dx_out
    exact jet_test (contDiff_dy hf (by decide)) (hp.dy (hf.differentiable (by decide))) he.dy_out
  intro p h
  simp [he p h]

lemma trial (hv : IsUpper V) (h : CutModes f X Y) : Trials.Trial (graphJet (physical 1 f)) := by
  have hc := h.regular 1
  have hd := h.dom hv (one_mul tau)
  refine ⟨graph_domain hc (h.seed_per.stretch (one_mul tau)) (physical_zero 1 f),
    hc.continuous,hd.axial,hd.normal,fun p hp => ?_⟩
  change physical 1 f p = 0
  rcases hp.eq_or_lt with hp|hp
  · rw [physical_apply,ite_eq_left hp.ge]
    apply h.trace.zero
    simp [abs_div,← hp]
  exact physical_zero _ _ _ hp

end Tangential.Certificate.TrialBound
