module
public import Proofs.PhaseFlux.Cartesian

/-! All the Cartesian derivatives of the difference between the averaged flux and the action are flat. -/
@[expose] public noncomputable section
namespace Tangential.PhaseFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseInterior PhaseBuild PhaseBound PhaseWindow PhaseUpper
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

variable {V W : ℝ → Data} 

variable (d : Built g c A I)

lemma variance (n : ℕ) :
    Bounded (PhaseWindow.disk I) (n+1)
      (fun t => cart d t - PhaseLaw.flux (polU d n t) (polV d n t)) := by
  have hs := stable_patch g c
  have h₁ := PhaseAverage.mean_bounds hs (mov d n) (actual_angle d)
  have h₂ := PhaseAverage.mean_bounds hs (truncated d n) (rov d n)
  rw [zero_add] at h₂
  refine (h₁.add h₂).congr ?_
  filter_upwards [d.valid] with t ht p hp
  filter_upwards [(opened d.geo c).mem_nhds (zone_patch d hp)] with q hq
  have hu := momentum d ht
  have hv := PhaseInterior.angular d ht
  have ha := narrow (pol_reg d n t).2
  have hb := narrow (pol_reg d n t).1.angular
  change mean (mom d t - polV d n t) (ang d t) q +
      mean (polV d n t) (ang d t - polA d n t) q =
    mean (mom d t) (ang d t) q - mean (polV d n t) (polA d n t) q
  rw [mean_sub hs (u:=mom d t) (v:=polV d n t) (w:=ang d t) hu ha hv hq,
    mean_comm (polV d n t) (ang d t - polA d n t),mean_sub hs (u:=ang d t) (v:=polA d n t)
      (w:=polV d n t) hv hb ha hq,mean_comm (polA d n t),mean_comm (ang d t) (polV d n t)]
  abel

theorem cartesian (n : ℕ) :
    Bounded (PhaseWindow.disk I) n (fun t => cart d t - PhaseScalar.level) := by
  have h₁ := variance d n
  have h₂ : Bounded (PhaseWindow.disk I) (n+1) (fun t =>
      PhaseLaw.flux (polU d n t) (polV d n t) - PhaseScalar.level) := small_flux d n
  have hh := (h₁.add h₂).map (Q:=Rate (PhaseWindow.disk I) n 0) (fun {_} h =>
    h.mono (Nat.le_succ _) le_rfl)
  refine hh.congr (Eventually.of_forall fun t p _ => Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end Tangential.PhaseFlux
