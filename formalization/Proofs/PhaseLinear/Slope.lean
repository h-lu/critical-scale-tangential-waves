module
public import Proofs.PhaseShift.Upper

/-! Extracting first variations from the already constructed polynomial residuals. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLinear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseScale PhaseLaw PhasePoly PhaseStep PhaseBuild
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v w z a B b f : Data}
  {k l : Point → ℝ} {D M W V R : ℝ → Data} {K : ℝ → Point → ℝ}

lemma vanish (hi : FP g c 1 (fun _ => u) W v)
    (he : Error (band g c) (Regular g c) 2 W 0 R) :
    EqOn v 0 (band g c) := by
  obtain ⟨r,hr,h₀,h₁⟩ := hi.rem
  intro p hp
  have hh (t : ℝ) := (h₁ t hp).symm.trans (he.zero_eq t hp)
  have hz : u p = 0 := by simpa using hh 0
  funext s
  have hc := (hr.line_continuous hp s).sub (continuous_id'.mul (he.poly.line_continuous hp s))
  have hd := PhasePoly.remove (n:=1) hc (fun t => by
    have h := congrFun (hh t) s
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_one,hz,Pi.zero_apply,zero_add] at h
    simp only [Pi.sub_apply,Pi.mul_apply,pow_one]
    linear_combination h)
  simpa only [Pi.sub_apply,Pi.mul_apply,zero_mul,sub_zero,h₀ hp,Pi.zero_apply] using hd

lemma delay (hi : FP g c 1 (fun _ => u) W v) :
    FP g c 1 (fun _ => 0) (fun t => t • W t) u :=
  ⟨hi.lo.zero,hi.hi.shift,W,hi.hi,hi.base one_pos,by simp [EqOn]⟩

lemma drift (hk : KP g c 1 (fun _ => k) K l)
    (hu : FP g c 1 (fun _ => u) W w) :
    FP g c 1 (fun _ => scalar k*theta u) (fun t => PhaseLaw.drift t (K t) (W t))
      (slowD u + PhasePoly.transport k l u w) := by
  have hh := (delay hu.slow).add (hk.scalar.times one_pos hu.angular)
  simpa only [zero_add] using! hh

lemma gap (ha : MP g c 1 (fun _ => 1) M a)
    (hk : KP g c 1 (fun _ => k) K l)
    (hu : FP g c 1 (fun _ => u) W w) (hv : FP g c 1 (fun _ => v) V z)
    (he : Error (band g c) (Regular g c) 2
      (fun t => PhaseLaw.gap t (M t) (K t) (W t) (V t)) 0 R) :
    EqOn (a*v + z - (slowD u + PhasePoly.transport k l u w)) 0 (band g c) := by
  have hh := (ha.times one_pos hv).sub (drift hk hu)
  simp only [one_mul] at hh
  exact vanish hh he

def variation (a B b u w : Data) :=
  a * potential B u + ((2:ℝ) • (b*u+B*w) - (w*u+u*w)) - dn (a*dn u+dn w)

lemma force (ha : MP g c 1 (fun _ => 1) M a)
    (hb : MP g c 1 (fun _ => B) D b)
    (hk : KP g c 1 (fun _ => k) K l)
    (hu : FP g c 1 (fun _ => u) W w) (hv : FP g c 1 (fun _ => v) V z)
    (he : Error (band g c) (Regular g c) 2
      (fun t => PhaseLaw.force t (M t) (D t) (K t) (W t) (V t)) 0 R) :
    EqOn (variation a B b u w - (slowD v + PhasePoly.transport k l v z)) 0 (band g c) := by
  have hp := ((hb.times one_pos hu).smul 2).sub (hu.mul hu one_pos)
  have hh := ((ha.times one_pos hp).sub (ha.times one_pos hu.normal).normal).sub (drift hk hv)
  simp only [one_mul] at hh
  exact vanish hh he

end Tangential.PhaseLinear
