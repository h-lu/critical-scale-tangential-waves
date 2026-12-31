module
public import Proofs.PhaseWindow.Trunc

/-! The polynomial remainders are uniformly controlled on the closed phase band. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {U V : ℝ → Data} {j : ℝ → Point → ℝ}
variable (d : Built g c A I)

def fields (U : ℝ → Data) : ℝ → Profile := fun t => write (U t)

include d

lemma inside (hx : x ∈ wRange I) : param x ∈ band g c :=
  zone_band d.act d.geo d.range.2 (param_mem hx)

lemma nearby (hx : x ∈ wRange I) : ∀ᶠ z in 𝓝 x, param z ∈ band g c :=
  param.continuous.continuousAt.eventually ((open_band d.geo c).mem_nhds (inside d hx))

lemma from_band (h : ∀ t x, param x ∈ band g c → F t x = G t x) :
    Near (window I) F G := by
  refine Eventually.of_forall fun t x hx => ?_
  filter_upwards [nearby d hx] with z hz
  exact h _ _ hz

lemma profiles (h : PhasePoly.Profiles g c U) : Rapid (window I) 0 (fields U) := by
  induction h with
  | @const u hu =>
    apply rapid_of
    · exact Eventually.of_forall fun t x hx => hu.smooth d.act d.geo d.range.2 hx
    intro m a ha
    obtain ⟨C,hC,hb⟩ := hu.bound d.act d.geo d.range.2 ha m
    exact ⟨C,hC,Eventually.of_forall fun _ x hx => (hb _ hx).trans_eq (by simp)⟩
  | add _ _ ih ik => exact ih.add ik
  | shift _ ih => exact (parameter (window I)).moderate.times ih
  | congr _ _ he ih =>
    exact ih.congr (from_band d (fun t x hx => congrFun (he t hx) x.2.2.1))

lemma speeds (h : PhasePoly.Rates g c j) : Bounded (disk I) 0 j := by
  induction h with
  | const hk =>
    exact frequency d.geo (fun p hp => hk.smooth _ (zone_band d.act d.geo d.range.2 hp))
      hk.periodic
  | add _ _ ih ik => exact ih.add ik
  | shift _ ih => exact (parameter (disk I)).mul ih
  | congr _ _ he ih =>
    refine ih.congr (Eventually.of_forall fun t p hp => ?_)
    filter_upwards [(open_band d.geo c).mem_nhds (zone_band d.act d.geo d.range.2 hp)] with q hq
    exact he t hq

lemma remainder {n : ℕ}
    (h : PhasePoly.Error (band g c) (Regular g c) n U 0 V) :
    Rapid (window I) n (fields U) := by
  refine ((profiles d h.poly).power n).congr (from_band d ?_)
  exact fun t x hx => congrFun (h.zero_eq t hx).symm x.2.2.1

lemma speed_remainder {n : ℕ} {l : ℝ → Point → ℝ}
    (h : PhasePoly.Error (band g c) (PhaseScale.Freq g c) n j PhaseScalar.level l) :
    Bounded (disk I) n (fun t => j t - PhaseScalar.level) := by
  have hb := (powers (disk I) n).mul (speeds d h.poly)
  refine hb.congr (Eventually.of_forall fun t p hp => ?_)
  filter_upwards [(open_band d.geo c).mem_nhds (zone_band d.act d.geo d.range.2 hp)] with q hq
  simp only [Pi.mul_apply,Pi.sub_apply,h.eqn t hq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_sub_cancel_left]

lemma rapidV (n : ℕ) : Rapid (window I) 0 (approxV d n) :=
  profiles d (d.coeff.expansion.good n).trial.momentum

end Tangential.PhaseWindow
