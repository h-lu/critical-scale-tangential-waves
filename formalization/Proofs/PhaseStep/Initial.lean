module
public import Proofs.PhaseStep.Slice

/-! The exact order-zero solution in the first-order system. -/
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

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def first (g : Geometry) := scalar (PhaseScale.rate g c) * theta (initial b g)

structure Start (g : Geometry) (A D : ℝ → Data) (K : ℝ → Point → ℝ) (W V : ℝ → Data) : Prop where
  metric : A 0 = 1
  upper : D 0 = PhaseScale.upper g c
  speed : K 0 = PhaseScale.rate g c
  profile : W 0 = initial b g
  momentum : V 0 = first b g

structure Constant (g : Geometry) (c : Cells) (A D : ℝ → Data) (K : ℝ → Point → ℝ)
    (W V : ℝ → Data) : Prop where
  metric : ∀ t, Same g c (A t) (A 0)
  upper : ∀ t, Same g c (D t) (D 0)
  speed : ∀ t, Same g c (K t) (K 0)
  profile : ∀ t, Same g c (W t) (W 0)
  momentum : ∀ t, Same g c (V t) (V 0)

lemma first_gap (b : Frame c c.LStar) (g : Geometry) :
    gap 0 1 (PhaseScale.rate g c) (initial b g) (first b g) = 0 := by
  rw [gap,one_mul,PhaseLaw.drift,zero_smul,zero_add,first,sub_self]

include h hg

lemma rate_freq : Freq g c (PhaseScale.rate g c) := ⟨rate_basic h hg,rate_period hg c⟩

lemma first_reg : Regular g c (first b g) :=
  (initial_regular b h hg).angular.scale (rate_freq h hg)

lemma first_force (hp : p ∈ band g c) :
    force 0 1 (PhaseScale.upper g c) (PhaseScale.rate g c) (initial b g) (first b g) p = 0 := by
  have he := (Coeff.scalar (rate_freq h hg)).angular (initial_regular b h hg).angular hp
  change theta (first b g) p = _ at he
  rw [force,one_mul,one_mul,PhaseLaw.drift,zero_smul,zero_add]
  funext s
  simp only [potential,Pi.sub_apply,Pi.mul_apply,he,Pi.smul_apply,smul_eq_mul,scalar,Pi.zero_apply]
  linear_combination PhaseScale.equation b h hg hp s

lemma first_flux (hp : p ∈ band g c) :
    PhaseLaw.flux (initial b g) (first b g) p = PhaseScalar.level p := by
  rw [PhaseLaw.flux,first,PhaseOrbit.mean_scale ((rate_freq h hg).inv p hp)]
  exact PhaseScale.flux b h hg hp

lemma initial_order (ht : Trial g c A D K W V) (hs : Start b g A D K W V) :
    Order g c A D K W V 1 := by
  obtain ⟨e,he⟩ := Error.start (ht.metric.gap ht.speed ht.profile ht.momentum)
    (Regular.zero hg c) (by rw [hs.metric,hs.speed,hs.profile,hs.momentum,first_gap]; exact fun _ _ => rfl)
  obtain ⟨r,hr⟩ := Error.start (ht.metric.force ht.upper ht.speed ht.profile ht.momentum)
    (Regular.zero hg c) (by
      rw [hs.metric,hs.upper,hs.speed,hs.profile,hs.momentum]; exact fun _ hp => first_force b h hg hp)
  obtain ⟨j,hj⟩ := Error.start (ht.profile.flux ht.momentum) (Freq.act g c)
    (by rw [hs.profile,hs.momentum]; exact fun _ hp => first_flux b h hg hp)
  exact ⟨e,r,j,he,hr,hj⟩

end Tangential.PhaseStep
