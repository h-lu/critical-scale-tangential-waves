module
public import Proofs.PhaseStep.Cancel

/-! The exact induction step in the small parameter, allowing a new upper coefficient at the following order. -/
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

def append {X : Type} [AddCommGroup X] [Module ℝ X] (n : ℕ) (f : ℝ → X) (u : X) :=
  fun t : ℝ => f t + t^n • u

lemma append_zero {X : Type} [AddCommGroup X] [Module ℝ X] (hn : 0 < n) (f : ℝ → X) (u : X) :
    append n f u 0 = f 0 := by rw [append,zero_pow hn.ne',zero_smul,add_zero]

lemma append_constant {X : Type} [AddCommGroup X] [Module ℝ X]
    {f : ℝ → Point → X} {u : Point → X} (hf : ∀ t, Same g c (f t) (f 0)) (hu : Same g c u 0)
    (hn : 0 < n) : ∀ t, Same g c (append n f u t) (append n f u 0) := by
  intro t p hp hz
  rw [append_zero hn,append,Pi.add_apply,Pi.smul_apply,hf t p hp hz,hu p hp hz,Pi.zero_apply,
    smul_zero,add_zero]

structure Coefficient (g : Geometry) (c : Cells) (l : Point → ℝ) (w z : Data) : Prop where
  speed : Freq g c l
  profile : Regular g c w
  momentum : Regular g c z
  zero_speed : Same g c l 0
  zero_profile : Same g c w 0
  zero_momentum : Same g c z 0
  gauge : ∀ p ∈ band g c, ∀ j, p.2.2 = polar j 0 → 0 ≤ j → phase g c w p

structure Good (g : Geometry) (A D : ℝ → Data) (K : ℝ → Point → ℝ) (W V : ℝ → Data)
    (n : ℕ) : Prop where
  trial : Trial g c A D K W V
  start : Start b g A D K W V
  constant : Constant g c A D K W V
  order : Order g c A D K W V n

variable {b}

lemma raise_order (ha : Multipliers g c A) (ha0 : A 0 = 1)
    (he : Errors g c A D K W V n E R J) (hn : 0 < n)
    (hD : Multipliers g c D) (hK : PhasePoly.Rates g c K) (hW : Profiles g c W)
    (hV : Profiles g c V) (hb : Coeff g c B) (hw : Coefficient g c l w z)
    (hc : Cancel g c (D 0) (K 0) (W 0) (V 0) (E 0) (R 0) (J 0) l w z) :
    Order g c A (append (n+1) D B) (append n K l) (append n W w) (append n V z) (n+1) := by
  have hd := Inc.higher hD hb n
  have hk := Inc.change hK hw.speed n
  have hu := Inc.change hW hw.profile n
  have hv := Inc.change hV hw.momentum n
  obtain ⟨e,he'⟩ := he.gap.next (Inc.gap ha ha0 hk hu hv hn) hc.gap
  obtain ⟨r,hr'⟩ := he.force.next (Inc.force ha ha0 hd hk hu hv hn) hc.force
  obtain ⟨j,hj'⟩ := he.flux.next (hu.flux hv hn) hc.flux
  exact ⟨e,r,j,he',hr',hj'⟩

lemma advance (hr : Good b g A D K W V n) (he : Errors g c A D K W V n E R J)
    (hn : 0 < n) (hb : Coeff g c B) (hb0 : Same g c B 0) (hw : Coefficient g c l w z)
    (hc : Cancel g c (D 0) (K 0) (W 0) (V 0) (E 0) (R 0) (J 0) l w z) :
    Good b g A (append (n+1) D B) (append n K l) (append n W w) (append n V z) (n+1) := by
  have t := hr.trial
  have s := hr.start
  have a := hr.constant
  have hn' := Nat.succ_pos n
  exact ⟨⟨t.metric,(Inc.higher t.upper hb n).hi,(Inc.change t.speed hw.speed n).hi,
      (Inc.change t.profile hw.profile n).hi,(Inc.change t.momentum hw.momentum n).hi⟩,
    ⟨s.metric,(append_zero hn' _ _).trans s.upper,(append_zero hn _ _).trans s.speed,
      (append_zero hn _ _).trans s.profile,(append_zero hn _ _).trans s.momentum⟩,
    ⟨a.metric,append_constant a.upper hb0 hn',append_constant a.speed hw.zero_speed hn,
      append_constant a.profile hw.zero_profile hn,append_constant a.momentum hw.zero_momentum hn⟩,
    raise_order t.metric s.metric he hn t.upper t.speed t.profile t.momentum hb hw hc⟩

end Tangential.PhaseStep
