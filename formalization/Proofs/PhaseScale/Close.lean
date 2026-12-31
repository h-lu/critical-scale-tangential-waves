module
public import Proofs.PhaseScale.Period

/-! A periodic linear correction on the full open physical band, including the undeformed path. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

lemma theta_congr {U : Set Point} (ho : IsOpen U) (he : EqOn u v U) :
    EqOn (theta u) (theta v) U := by
  intro p hp
  funext s
  have hh : (fun q => u q s) =ᶠ[𝓝 p] fun q => v q s := by
    filter_upwards [ho.mem_nhds hp] with q hq using congrFun (he hq) s
  exact DFunLike.congr_fun (hh.fderiv_eq (𝕜:=ℝ)) _

lemma wave_congr {U : Set Point} (hs : Stable U) (he : EqOn u v U) (hp : p ∈ U) :
    wave u p = wave v p := funext fun z => congrFun (he (hs p hp z.2)) z.1

lemma dn_congr {U : Set Point} (he : EqOn u v U) : EqOn (dn u) (dn v) U :=
  fun _ hp => congrArg deriv (he hp)

include hg

lemma periodic_indicator {A : Type} [Zero A] {v : Point → A}
    (he : ∀ p ∈ band g c, v (translated g p) = v p) (p : Point) :
    (band g c).indicator v (translated g p) = (band g c).indicator v p := by
  by_cases hp : p ∈ band g c
  · rw [indicator_of_mem hp,indicator_of_mem ((translate_mem hg p c).mpr hp),he _ hp]
  rw [indicator_of_notMem hp,indicator_of_notMem (mt (translate_mem hg p c).mp hp)]

include h in
lemma complete (hs : Source b g v m) (hr : Solved b g v m w n) :
    Correction b g v m ((band g c).indicator (restore g w)) ((band g c).indicator (speedUp g n)) := by
  have ho := open_band hg c
  have ht := stable g c
  have hw : EqOn ((band g c).indicator (restore g w)) (restore g w) (band g c) :=
    fun _ hp => indicator_of_mem hp _
  have hn : EqOn ((band g c).indicator (speedUp g n)) (speedUp g n) (band g c) :=
    fun _ hp => indicator_of_mem hp _
  have hf := speed_basic hg hr.basic
  have hp := fun p hp => restore_period b hg hs hr (p:=p) hp
  have hb : Basic (band g c) ((band g c).indicator (speedUp g n)) := by
    refine ⟨fun p hp => (hf.smooth _ hp).congr_of_eventuallyEq ?_,fun p hp t => ?_⟩
    · filter_upwards [ho.mem_nhds hp] with q hq using hn hq
    rw [hn (ht _ hp t),hn hp,hf.inv _ hp]
  have he := theta_congr ho hw
  refine ⟨⟨(restore_family hg hr.family).congr hw.symm,periodic_indicator hg
    (fun _ hq => (hp _ hq).1)⟩,⟨hb,periodic_indicator hg (fun _ hq => (hp _ hq).2)⟩,
    fun p hq s => ?_,fun p hq => ?_,fun p hq j hz hj => ?_,fun p hq hz => ?_⟩
  · rw [PhaseModel.linear,hn hq,dn_congr (dn_congr hw) hq,theta_congr ho he hq,hw hq]
    exact equation_restore b h hg hr hq s
  · rw [variation,hn hq,mean,wave_congr ht he hq]
    exact flux_restore b h hg hr hq
  · rw [phase,wave_congr ht hw hq]
    exact phase_correct b hg hr hq hz hj
  rw [hw hq,hn hq]
  exact start_restore b hs hr hq hz

include h in
theorem solve (hs : Source b g v m) : ∃ w n, Correction b g v m w n := by
  obtain ⟨w,n,hr⟩ := normalized b h hg hs
  exact ⟨_,_,complete b h hg hs hr⟩

end Tangential.PhaseScale
