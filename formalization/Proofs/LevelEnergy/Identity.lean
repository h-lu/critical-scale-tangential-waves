module
public import Proofs.LevelEnergy.Force

/-! The localized energy of the frozen field equals the tangential cutoff error. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

variable (e : Frozen c W R f k q)

lemma pointwise (hf : ContDiff ℝ 1 f) (hp : compactLine p) (c : Cells) (W : Field)
    (k : ℝ) (x : Pt) :
    Transverse.E (Deformation.potential c W) (jet (transverse p*f)) x +
      k * (transverse p*f) x ^ 2 =
      (load c W f k * (transverse (p*p)*f)) x +
      (dx f * dx (transverse (p*p)*f)) x + (dy f * dy (transverse (p*p)*f)) x +
      (transverse (deriv p)*f) x ^ 2 := by
  have hd := hf.differentiable one_ne_zero
  have he : deriv (p*p) x.2 = deriv p x.2*p x.2 + p x.2*deriv p x.2 :=
    ((hp.1.differentiable (by simp) _).hasDerivAt.mul
      (hp.1.differentiable (by simp) _).hasDerivAt).deriv
  simp only [Transverse.E,jet,Transverse.dx_cut hd hp,Transverse.dx_cut hd (squared hp),
    Transverse.dy_cut hd hp,Transverse.dy_cut hd (squared hp),Pi.mul_apply,Pi.add_apply,
    transverse,load,he]
  ring

include e

lemma test_eq (hp : compactLine p) :
    MovingTest.pair (load c W f k) (transverse (p*p)*f) =
      -MovingTest.pair (dx f) (dx (transverse (p*p)*f)) -
      MovingTest.pair (dy f) (dy (transverse (p*p)*f)) := by
  have h := local_form e
  have hh := squared hp
  have hf : ContDiff ℝ 1 (transverse (p*p)*f) :=
    ((hh.1.of_le (by simp)).comp contDiff_snd).mul (reg e)
  have hi := load_int e hp
  obtain ⟨hj,hz⟩ := source e hh
  have hm : Integrable ((load c W f k - transverse q * R) * (transverse (p*p)*f)) := by
    rw [sub_mul]; exact hi.sub hj
  have he := extend h (g:=load c W f k - transverse q * R) e.eq hf (compactZ hh f)
    (mul_test (val h) hh) (test_x (reg e) h hh) (test_y (reg e) h hh) hm
  rw [← he]
  have hp' (u v : Field) : MovingTest.pair u v = ∫ x, (u*v) x := rfl
  rw [hp'] at hz
  rw [hp',hp',sub_mul,integral_sub' hi hj,hz,sub_zero]

lemma energy (hp : compactLine p) :
    frozenQ c W (jet (transverse p*f)) + k * sqMass univ (transverse p*f) =
      sqMass univ (transverse (deriv p)*f) := by
  have h := local_form e
  have ht := test_eq e hp
  have hi := load_int e hp
  have hx : Integrable (dx f * dx (transverse (p*p)*f)) :=
    (test_x (reg e) h (squared hp)).int (fst h)
  have hy : Integrable (dy f * dy (transverse (p*p)*f)) :=
    (test_y (reg e) h (squared hp)).int (snd h)
  have hu := (cut_mem (val h) hp).integrable_sq
  have hv := (cut_mem (val h) hp.der).integrable_sq
  simp only [jet] at hu hv
  have hh := (cut_form (reg e) h hp).2.1.1
  have hj : Integrable (Transverse.E (Deformation.potential c W) (jet (transverse p*f))) := by
    simp only [SquareJet,region,Measure.restrict_univ] at hh
    exact (hh.2.1.integrable_sq.add hh.2.2.integrable_sq).add (potential_integrable e hp)
  rw [Transverse.plane_E,sqMass,sqMass,Measure.restrict_univ,← integral_const_mul,
    ← integral_add hj (hu.const_mul _)]
  simp_rw [pointwise (reg e) hp]
  have hl := integral_add' (hi.add hx) hy
  have hm := integral_add' ((hi.add hx).add hy) hv
  have hn := integral_add' hi hx
  simp only [Pi.add_apply] at hl hm hn
  rw [hm,hl,hn]
  have hp' (u v : Field) : MovingTest.pair u v = ∫ x, (u*v) x := rfl
  simp only [hp'] at ht
  linarith only [ht]

end Tangential.LevelEnergy
