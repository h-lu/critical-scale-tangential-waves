module
public import Proofs.PhaseAction.Integral

/-! Transferring all derivative estimates from the Cartesian disk to the closed action interval. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAction
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseUpper PhaseBound PhaseAverage PhaseInterior

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t r : ℝ} {q v : KPoint} {p : Point} {U : Set Point} {K : Speed}
  {H : ℝ → Speed} {n m : ℕ}

open PhaseWindow

variable (d : Built g c A I)
include d

lemma lift_dir (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Smooth (PhaseInterior.patch g c) (H t))
    (hf : Bounded (PhaseWindow.disk I) n (fun t => H t ∘ toSpeed)) (v : KPoint) :
    Bounded (PhaseWindow.disk I) n (fun t => dir v (H t) ∘ toSpeed) := by
  have hm := motion d.geo c
  have hb := PhaseAverage.bounded (D:=PhaseWindow.disk I) (w:=fun _ => v.2.2)
    (F:=fun t => dir e (dir e (H t ∘ toSpeed))) hm
    (fun _ => zone_patch d) (fun _ _ hr => stable hr) continuous_const
    (hs.mono (fun _ ht => smooth_dir hm (smooth_dir hm ht.compose e) e))
    ((hf.next e).next e)
  refine ((hf.next (horizontal v)).add hb).congr ?_
  filter_upwards [hs] with t ht p hp
  filter_upwards [hm.opened.mem_nhds (zone_patch d hp)] with x hx
  exact directions hm ht hx v

theorem estimates (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Smooth (PhaseInterior.patch g c) (H t))
    (hf : Bounded (PhaseWindow.disk I) n (fun t => H t ∘ toSpeed)) :
    Bounded (actions I) n H := by
  intro m
  induction m generalizing H with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hf.base
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [hs] with t ht q hq
      have hh := ht _ (zone_patch d (in_disk hq))
      rwa [to_at hq.2.1] at hh
    filter_upwards [hb] with t ht q hq
    have hh := ht _ (in_disk hq)
    rw [Function.comp_apply,to_at hq.2.1] at hh
    exact hh
  | succ m ih =>
    refine ⟨ih hs hf,fun v => ?_⟩
    exact ih (H:=PhaseBound.diff v H) (hs.mono fun _ ht => ht.next v) (lift_dir d hs hf v)

end Tangential.PhaseAction
