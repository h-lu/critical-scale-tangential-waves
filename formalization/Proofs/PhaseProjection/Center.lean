module
public import Proofs.PhaseLinear.Correction

/-! Reflection about the cosine axis forces the centered sine derivative to vanish. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

open PhaseDisk

lemma reflected (Z : Pt) : polar (action Z) (-angle Z) = (Z.1,-Z.2) := by
  have h := congrArg (fun x : Pt => (x.1,-x.2)) (represent Z)
  rw [← h]
  apply Prod.ext <;> simp [polar]

variable (d : PhaseBuild.Built g c A I)

include d in
lemma even_F {j : ℝ} (hj : j ∈ Ico 0 c.jMax) : EvenZ (c.F j) := by
  rcases hj.1.eq_or_lt with he|hp
  · rw [← he]
    simp [Cells.F,EvenZ,liftLine]
  have hh : j ∈ Ioo 0 c.jMax := ⟨hp,hj.2⟩
  rw [ActionData.angular hh]
  intro s t
  rw [stretch_apply,stretch_apply,mul_neg]
  exact (d.act.planar.wave (d.act.physical hh).1).2.2.2.1 s _

lemma even_U {Z : Pt} (hz : action Z ≤ I) (y s : ℝ) :
    U d (1,y,(Z.1,-Z.2)) s = U d (1,y,Z) s := by
  have hp : (1,y,Z) ∈ band g c := zone_band d.act d.geo d.range.2
    (show (1,y,Z) ∈ zone I from ⟨⟨zero_le_one,le_rfl⟩,hz⟩)
  have hj : action Z / fourThirds (g.slopePath 1 y) ∈ Ico 0 c.jMax :=
    ⟨div_nonneg (act Z) (fourThirds_pos hp.1).le,hp.2⟩
  have h (α : ℝ) : U d (1,y,polar (action Z) α) s = g.Wpath c 1 y s α (action Z) :=
    d.coeff.leading d.act d.geo d.range.2 ⟨zero_le_one,le_rfl⟩ y s α ⟨act Z,hz⟩
  have hm := h (-angle Z)
  have ha := h (angle Z)
  rw [reflected] at hm
  rw [represent] at ha
  rw [hm,ha]
  simp only [Geometry.Wpath,even_F d hj _ _]

lemma sine (y : ℝ) : step ey (U d) (center y) = 0 := by
  funext s
  let f := fun t : ℝ => U d (center y + t • ey) s
  have hd : HasDerivAt f (step ey (U d) (center y) s) 0 :=
    PhaseSection.line (u_reg d).family (inside d y) ey s
  have he : (fun t => f (-t)) =ᶠ[𝓝 (0:ℝ)] f := by
    have hc : ContinuousAt (fun t : ℝ => action (0,t)) 0 :=
      (act_analytic (0,0)).continuousAt.comp (f:=fun t => (0,t)) (by fun_prop)
    filter_upwards [hc.eventually (gt_mem_nhds
      (show action (0,0) < I from act_zero.trans_lt d.range.1))] with t ht
    simpa [f,PhaseLinear.center,ey] using even_U d (Z:=(0,t)) ht.le y s
  have hn := hd.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  have h := hd.unique (hn.congr_of_eventuallyEq he.symm)
  rw [Pi.zero_apply]
  linarith

end Tangential.PhaseProjection
