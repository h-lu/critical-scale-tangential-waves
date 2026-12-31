module
public import Proofs.PeriodicWeak.Smooth

/-! Reflection on either side of the pairing, on the full arclength cover. -/
@[expose] public noncomputable section
namespace Tangential.TubeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak PeriodicWeak MovingTest

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

lemma extend_ae {T : ℝ} (ht : 0 < T) {P : ℝ → Prop} (hp : Function.Periodic P T)
    (he : ∀ᵐ y ∂volume.restrict (Ico 0 T), P y) : ∀ᵐ y, P y := by
  rw [ae_restrict_iff' measurableSet_Ico] at he
  have hh (m : ℤ) : ∀ᵐ y : ℝ, y + m • T ∈ Ico 0 T → P (y+m • T) :=
    (measurePreserving_add_right volume (m • T)).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hh] with y hy
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico ht y 0
  rw [zero_add] at hm
  exact hp.zsmul m y ▸ hy m hm

lemma periodic_rep {T : ℝ} {p q : Line} (hp : Function.Periodic p T)
    (he : p =ᵐ[volume] q) (hc : Continuous q) : Function.Periodic q T := by
  have hh : (fun y => q (y+T)) =ᵐ[volume] q := by
    filter_upwards [(measurePreserving_add_right volume T).quasiMeasurePreserving.ae he,
      he] with y hh hy
    exact hh.symm.trans ((hp y).trans hy)
  exact congrFun (((hc.comp (continuous_id'.add continuous_const)).ae_eq_iff_eq volume hc).mp hh)

variable (b : Setup g h R)
include b

lemma proj_data (hf : L g.Ω f) (hr : TubeLap.Profile g h r) :
    Datum g.ell (g.projected h r f) :=
  ⟨TubeWeak.periodic b hr _,TubeWeak.integrable b hf hr⟩

lemma all_fibers (hf : L g.Ω f) : ∀ᵐ y, Fiber g h y (g.tubeField h f) := by
  refine extend_ae b.geo.length (P:=fun y => Fiber g h y (g.tubeField h f)) ?_
    (b.toTube.fibers hf)
  intro y
  simp only [Fiber,Reflection.tube_period b.geo]

lemma all_reflect (hw : g.reflectedD h R w) :
    ∀ᵐ y, ∀ᵐ s ∂ν g h, g.tubeField h w.2.1 (y,s) =
      2*g.projected h R w.1.1 y*R (y,s) - g.tubeField h w.1.1 (y,s) := by
  refine extend_ae b.geo.length ?_ (panel_ae (g:=g) (h:=h) (P:=fun p => g.tubeField h w.2.1 p =
    2 * g.projected h R w.1.1 p.1 * R p - g.tubeField h w.1.1 p) (Setup.reflects hw))
  intro y
  simp only [Reflection.tube_period b.geo,b.periodic w.1.1 y,b.input.2.2.2.1 y]

lemma back (hw : g.reflectedD h R w) (hr : TubeLap.Profile g h r) :
    g.projected h r w.2.1 =ᵐ[volume] g.projected h (mirror g h R r) w.1.1 := by
  filter_upwards [all_fibers b hw.1.2.1,all_reflect b hw] with y hy he
  let F := g.tubeField h w.1.1
  have hm : ∀ᵐ s ∂ν g h, mirror g h R r (y,s) =
      2*g.sectionPair h r R y * R (y,s) - r (y,s) :=
    Eventually.of_forall fun _ => mirror_eq _ _ _ _ _
  unfold Geometry.projected
  rw [line_reflect b hy (on_line b hr y) he,
    coeff_swap g h y (mirror g h R r) (g.tubeField h w.1.1),
    line_reflect b (on_line b hr y) hy hm,coeff_swap g h y r F]
  ring

end Tangential.TubeMoment
