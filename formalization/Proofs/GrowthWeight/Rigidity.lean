module
public import Proofs.GrowthWeight.Section

/-! Vanishing conserved pairing implies dependence on the translation in the admissible growth range. -/
@[expose] public noncomputable section
namespace Tangential.GrowthWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE GrowingFlux Transverse LiftGap
open MovingTest GrowingSmooth

variable {c : Cells} {W R U F : Field} {ν w η b : ℝ} {u : Jet}

def Allows (c : Cells) (W R : Field) (ν : ℝ) :=
  ∃ d > 0, ∃ r p : Line, Continuous r ∧ Slope ν r p ∧ GapTest c W R d r

lemma Allows.mono (h : Allows c W R ν) (hw : w ≤ ν) : Allows c W R w := by
  obtain ⟨d,hd,r,p,hr,hp,he⟩ := h
  obtain ⟨a,ha,hν,hb⟩ := hp.decay
  exact ⟨d,hd,r,p,hr,{hp with decay := ⟨a,ha,hw.trans_lt hν,hb⟩},he⟩

lemma allows_const (he : Coercive c W R b) (hν : 0 ≤ ν) (hb : ν^2 < b) :
    Allows c W R ν := by
  obtain ⟨a,ha,hb'⟩ := exists_between (Real.lt_sqrt_of_sq_lt hb)
  have hl : 0 < a := hν.trans_lt ha
  refine ⟨b-a^2,sub_pos.mpr (by nlinarith [sq_sqrt (show 0 ≤ b by nlinarith)]),fun _ => a,Data.shade a,
    continuous_const,constant hl ha,?_⟩
  intro f hf ho hr q hq
  have hk := he _ (hf.cut hq) (ortho_cut ho q) (moment_cut hr hq)
  change b * sqMass univ (transverse q*f) + 4 * penalty R (transverse q*f) ≤ _ at hk
  have hx : (∫ z, (a*q z*size f z)^2) = a^2*sqMass univ (transverse q*f) := by
    rw [cut_mass hf hq,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [hx]
  linarith only [hk]

theorem rigidity (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ha : Allows c W R ν) (hη : η ∈ Icc 0 1)
    (h : Reduced (potential c W) R η u) (k : Realizes (potential c W) R η u F)
    (a : Translation (potential c W) R U)
    (hg : Controlled u.1 (fun t => ν*|t|)) (hz : bracket R U η u = 0) :
    ∃ b : ℝ, F = b • U := by
  obtain ⟨d,hd,r,p,hr,hp,he⟩ := ha
  have hs := solves h k a hz
  have hm := hp.vanish hr (size_cont hs.reg) (growth h k hg) (he.poincare hc hw hs hη) hd
  exact proportional h k a hz (size_zero hs.reg hm)

end Tangential.GrowthWeight

