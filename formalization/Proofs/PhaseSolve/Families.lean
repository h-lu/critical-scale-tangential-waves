module
public import Proofs.PhaseSolve.Solution

/-! Covariant graph-valued families and scalar pairings on a rotation-invariant domain. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSolve
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

structure Cov (U : Set Point) (Y : Point → H c.LStar) : Prop where
  smooth : ∀ p ∈ U, ContDiffAt ℝ ∞ Y p
  spin : ∀ p ∈ U, ∀ α, Y (sweep p α) = turn b α (Y p)

structure Target (U : Set Point) (m : Point → ℝ) : Prop extends Basic U m where
  zero : ∀ p ∈ U, PhaseScalar.level p = 0 → m p = 0

structure Adjusted (U : Set Point) (Y : Point → H c.LStar) (m : Point → ℝ) : Prop where
  cov : Cov b U Y
  target : Target U m
  ready : ∀ p ∈ U, 0 < action p.2.2 → Ready b p.2.2 (Y p) (m p)

lemma project {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : Pt → A}
    (hf : ContDiffAt ℝ ∞ f p.2.2) : ContDiffAt ℝ ∞ (fun q : Point => f q.2.2) p :=
  hf.comp p (f:=fun q : Point => q.2.2) (by fun_prop)

variable {b} in
lemma Cov.mono {V : Set Point} (hy : Cov b U Y) (hs : V ⊆ U) : Cov b V Y :=
  ⟨fun p hp => hy.smooth p (hs hp),fun p hp => hy.spin p (hs hp)⟩

variable {b} in
lemma Cov.pair (hy : Cov b U Y) (hw : Cov b U W) :
    Basic U (fun p => ⟪Y p,b.R (W p)⟫ / c.LStar) := by
  constructor
  · intro p hp
    exact ((hy.smooth p hp).inner ℝ
      (b.R.contDiff.contDiffAt.comp p (hw.smooth p hp))).div_const _
  intro p hp α
  rw [hy.spin _ hp,hw.spin _ hp,turn_inner]

variable {b} in
lemma Cov.sub (hy : Cov b U Y) (hw : Cov b U W) : Cov b U (fun p => Y p-W p) :=
  ⟨fun p hp => (hy.smooth p hp).sub (hw.smooth p hp),
    fun p hp _ => by rw [hy.spin _ hp,hw.spin _ hp,map_sub]⟩

variable {b} in
lemma Cov.scale (hy : Cov b U Y) (hf : Basic U m) : Cov b U (fun p => m p • Y p) :=
  ⟨fun p hp => (hf.smooth p hp).smul (hy.smooth p hp),
    fun p hp _ => by rw [hy.spin _ hp,hf.inv _ hp,map_smul]⟩

lemma Target.mono {V : Set Point} (hm : Target U m) (hs : V ⊆ U) : Target V m :=
  ⟨hm.toBasic.mono hs,fun p hp => hm.zero p (hs hp)⟩

include h
variable (hu : DiskDomain c U)
include hu

lemma cov_E : Cov b U (fun p => E b p.2.2) :=
  ⟨fun p hp => project (E_smooth b h (hu.small p hp)),
    fun p hp => E_spin b h (hu.small p hp)⟩

lemma cov_forcing : Cov b U (fun p => forcing b p.2.2) :=
  ⟨fun p hp => project (forcing_smooth b h (hu.small p hp)),
    fun p hp => forcing_spin b h (hu.small p hp)⟩

lemma basic_delta : Basic U (fun p => delta c p.2.2) :=
  ⟨fun p hp => project (delta_smooth h (hu.small p hp)),fun p _ => delta_spin c p.2.2⟩

lemma basic_inertia : Target U (fun p => inertia c p.2.2) := by
  refine ⟨⟨fun p hp => project (inertia_smooth h (hu.small p hp)),fun p _ α => ?_⟩,
    fun p _ hz => ?_⟩
  · simp only [inertia,speed,sweep,spin_act]
  rw [inertia,level_zero.mp hz,act_zero,zero_div]

lemma cov_base (hy : Cov b U Y) :
    Cov b (regular b U) (fun p => baseSolve b p.2.2 (Y p)) := by
  refine ⟨fun p hp => (project (base_smooth b h (hu.small p hp.1) hp.2.1)).clm_apply
    (hy.smooth p hp.1),fun p hp α => ?_⟩
  rw [hy.spin p hp.1]
  exact base_spin b h (hu.small p hp.1) hp.2.1 α _

end Tangential.PhaseSolve
