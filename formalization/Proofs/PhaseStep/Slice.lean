module
public import Proofs.PhaseStep.Error

/-! Parameter slices at zero action and at zero deformation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseStep
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw PhasePoly
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A D W V R E : ℝ → Data} {K J : ℝ → Point → ℝ} {n : ℕ}
  {a B u v w z e r : Data} {k l m j : Point → ℝ} {t s : ℝ}

def Same (g : Geometry) (c : Cells) {X : Type} (u v : Point → X) :=
  ∀ p ∈ band g c, p.1 = 0 → u p = v p

lemma theta_slice (hu : Regular g c u) (hv : Regular g c v) (he : Same g c u v) :
    Same g c (theta u) (theta v) := by
  intro p hp hz
  funext s
  have he' : (fun t => u (sweep p t) s) = fun t => v (sweep p t) s :=
    funext fun t => congrFun (he _ (stable _ _ _ hp t) hz) _
  have hd := circle (stable g c) hu.family hp s 0
  rw [he',sweep_zero] at hd
  simpa only [sweep_zero] using hd.unique (circle (stable g c) hv.family hp s 0)

lemma theta_zero_slice (hu : Regular g c u) (he : Same g c u 0) : Same g c (theta u) 0 := by
  intro p hp hz
  funext s
  have hd := circle (stable g c) hu.family hp s 0
  have he' : (fun t => u (sweep p t) s) = fun _ => 0 :=
    funext fun t => congrFun (he _ (stable _ _ _ hp t) hz) _
  rw [he',sweep_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma slow_zero_slice (hu : Regular g c u)
    (he : ∀ p ∈ band g c, p.1 = 0 → u p = u (0,0,p.2.2)) : Same g c (slowD u) 0 := by
  intro p hp hz
  funext s
  let q := fun t : ℝ => (p.1,t,p.2.2)
  have hc : ContinuousAt q p.2.1 := by unfold q; fun_prop
  have hv : HasDerivAt q slow p.2.1 :=
    (hasDerivAt_const p.2.1 _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hd := HasFDerivAt.comp_hasDerivAt (l:=fun x => u x s) (f:=q) p.2.1
    (hu.family.param.base.diff hp s).hasFDerivAt hv
  refine hd.unique ((hasDerivAt_const p.2.1 (u (0,0,p.2.2) s)).congr_of_eventuallyEq ?_)
  filter_upwards [hc.eventually (hu.family.opened.mem_nhds hp)] with t ht
  exact congrFun (he _ ht hz) s

lemma mean_slice (hu : Same g c u v) (hv : Same g c w z) : Same g c (mean u w) (mean v z) := by
  intro p hp hz
  have h₁ : wave u p = wave v p :=
    funext fun x => congrFun (hu _ (stable _ _ _ hp x.2) hz) _
  have h₂ : wave w p = wave z p :=
    funext fun x => congrFun (hv _ (stable _ _ _ hp x.2) hz) _
  rw [mean,mean,h₁,h₂]

lemma mean_axis (u v : Data) (hp : PhaseScalar.level p = 0) : mean u (theta v) p = 0 := by
  have hw : wave (theta v) p = 0 := by
    funext x
    rw [wave,← at_axis hp,place,PhaseOrbit.origin,theta_zero]
    rfl
  rw [mean,hw]
  simp [pair]

lemma axis_error (he : Errors g c A D K W V n E R J) (hp : p ∈ band g c)
    (hz : PhaseScalar.level p = 0) : J 0 p = 0 := by
  apply PhasePoly.remove (n:=n) (he.flux.poly.continuous hp)
  intro t
  have hh := he.flux.eqn t hp
  rw [PhaseLaw.flux,mean_axis _ _ hz,Pi.add_apply,hz,zero_add,Pi.smul_apply,smul_eq_mul] at hh
  exact hh.symm

end Tangential.PhaseStep
