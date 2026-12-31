module
public import Proofs.PhasePoly.Rules

/-! Leading changes of the equation, momentum and averaged action under a coefficient update. -/
@[expose] public noncomputable section
namespace Tangential.PhasePoly
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}
  {A D M V W : ℝ → Data} {K J : ℝ → Point → ℝ}

variable {A' D' V' W' : ℝ → Data} {K' : ℝ → Point → ℝ} {n : ℕ}

def transport (k l : Point → ℝ) (u v : Data) := scalar l * theta u + scalar k * theta v
def changeGap (k l : Point → ℝ) (u w z : Data) := z - transport k l u w
def changeForce (B : Data) (k l : Point → ℝ) (u v w z : Data) :=
  ((2:ℝ) • (B*w) - (w*u + u*w)) - dn (dn w) - transport k l v z
def changeFlux (u v w z : Data) := mean z (theta u) + mean v (theta w)

namespace Inc

variable {z : Data}

lemma drift (hk : KP g c n K K' l) (hu : FP g c n W W' w) (hn : 0 < n) :
    FP g c n (fun t => PhaseLaw.drift t (K t) (W t))
      (fun t => PhaseLaw.drift t (K' t) (W' t)) (transport (K 0) l (W 0) w) := by
  have he := hu.slow.shift.add (hk.scalar.times hn hu.angular)
  rw [zero_add] at he
  exact he

lemma potential (hb : MP g c n D D' 0) (hu : FP g c n W W' w) (hn : 0 < n) :
    FP g c n (fun t => PhaseLaw.potential (D t) (W t))
      (fun t => PhaseLaw.potential (D' t) (W' t))
      ((2:ℝ) • (D 0*w) - (w*W 0+W 0*w)) := by
  have he := ((hb.times hn hu).smul 2).sub (hu.mul hu hn)
  rw [zero_mul,zero_add] at he
  exact he

lemma gap (ha : Multipliers g c A) (hia : A 0 = 1)
    (hk : KP g c n K K' l) (hu : FP g c n W W' w) (hv : FP g c n V V' z) (hn : 0 < n) :
    FP g c n (fun t => PhaseLaw.gap t (A t) (K t) (W t) (V t))
      (fun t => PhaseLaw.gap t (A t) (K' t) (W' t) (V' t))
      (changeGap (K 0) l (W 0) w z) := by
  have he := ((same ha).times hn hv).sub (hk.drift hu hn)
  rw [zero_mul,zero_add,hia,one_mul] at he
  exact he

lemma force (ha : Multipliers g c A) (hia : A 0 = 1) (hb : MP g c n D D' 0)
    (hk : KP g c n K K' l) (hu : FP g c n W W' w) (hv : FP g c n V V' z) (hn : 0 < n) :
    FP g c n (fun t => PhaseLaw.force t (A t) (D t) (K t) (W t) (V t))
      (fun t => PhaseLaw.force t (A t) (D' t) (K' t) (W' t) (V' t))
      (changeForce (D 0) (K 0) l (W 0) (V 0) w z) := by
  have he := (((same ha).times hn (hb.potential hu hn)).sub
    ((same ha).times hn hu.normal).normal).sub (hk.drift hv hn)
  simp only [zero_mul,zero_add,hia,one_mul] at he
  exact he

lemma flux (hu : FP g c n W W' w) (hv : FP g c n V V' z) (hn : 0 < n) :
    KP g c n (fun t => PhaseLaw.flux (W t) (V t))
      (fun t => PhaseLaw.flux (W' t) (V' t))
      (changeFlux (W 0) (V 0) w z) :=
  hv.average hu.angular hn

end Inc

end Tangential.PhasePoly
