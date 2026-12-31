module
public import Proofs.PhaseLaw.Frequency

/-! Angle-independent multipliers for rapidly decreasing periodic families. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

structure Coeff (g : Geometry) (c : Cells) (a : Data) : Prop where
  times : ∀ {u}, Regular g c u → Regular g c (a*u)
  inv : ∀ p ∈ band g c, ∀ t, a (sweep p t) = a p

namespace Coeff

lemma one (g : Geometry) (c : Cells) : Coeff g c 1 :=
  ⟨fun {_} hu => by rwa [one_mul],fun _ _ _ => rfl⟩

lemma add (ha : Coeff g c a) (hb : Coeff g c B) : Coeff g c (a+B) :=
  ⟨fun {_} hu => by rw [add_mul]; exact (ha.times hu).add (hb.times hu),
    fun p hp t => by simp only [Pi.add_apply,ha.inv p hp,hb.inv p hp]⟩

lemma mul (ha : Coeff g c a) (hb : Coeff g c B) : Coeff g c (a*B) :=
  ⟨fun {_} hu => by rw [mul_assoc]; exact ha.times (hb.times hu),
    fun p hp t => by simp only [Pi.mul_apply,ha.inv p hp,hb.inv p hp]⟩

lemma smul (ha : Coeff g c a) (t : ℝ) : Coeff g c (t • a) :=
  ⟨fun {_} hu => by rw [smul_mul_assoc]; exact (ha.times hu).smul t,
    fun p hp r => by simp only [Pi.smul_apply,ha.inv p hp]⟩

lemma upper (hg : g.Admissible) (hc : c.Lines) : Coeff g c (PhaseScale.upper g c) := by
  refine ⟨fun {u} hu => ⟨upper_mul hg hu.family hc.isUpper,fun p => ?_⟩,fun _ _ _ => rfl⟩
  funext s
  simp only [Pi.mul_apply,hu.periodic,PhaseScale.upper,restore,stretchLine,length_period hg]

lemma scalar (hk : Freq g c k) : Coeff g c (PhaseDecay.scalar k) :=
  ⟨fun {_} hu => hu.scale hk,fun p hp _ => congrArg (fun v : ℝ => fun _ : ℝ => v) (hk.inv p hp _)⟩

lemma position (g : Geometry) (c : Cells) : Coeff g c (stretchLine id) :=
  ⟨fun {_} hu => ⟨hu.family.position,fun p => by
    simp only [Pi.mul_apply,stretchLine,hu.periodic]⟩,fun _ _ _ => rfl⟩

lemma angular (ha : Coeff g c a) (hu : Regular g c u) :
    EqOn (theta (a*u)) (a*theta u) (band g c) := by
  intro p hp
  funext s
  have hh := circle (stable g c) (ha.times hu).family hp s 0
  have ht := (circle (stable g c) hu.family hp s 0).const_mul (a p s)
  simp only [Pi.mul_apply,ha.inv _ hp,sweep_zero] at hh ht
  exact hh.unique ht

end Coeff

end Tangential.PhaseLaw
