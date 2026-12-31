module
public import Proofs.LevelEnergy.Extend

/-! The normal source disappears against tangential multiples of the perpendicular solution. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

variable (e : Frozen c W R f k q)

lemma squared (hp : compactLine p) : compactLine (p*p) := ⟨hp.1.mul hp.1,hp.2.mul_right⟩

include e

lemma reg : ContDiff ℝ 1 f := by obtain ⟨_,_,h⟩ := e.member; exact h.reg
lemma local_form : localForm (jet f) := by
  obtain ⟨_,ha,h⟩ := e.member
  exact h.form ha

lemma source (hp : compactLine p) :
    Integrable ((transverse q * R)*(transverse p*f)) ∧
    MovingTest.pair (transverse q * R) (transverse p*f) = 0 := by
  have hr := (ModeWeak.coefficients e.planar e.matched e.direction).2
  have hq := (ModeWeak.cut_cap one_pos hr e.cont).l2 one_pos
    ((e.cont.comp continuous_snd).mul hr.smooth.continuous)
  have hi := (mul_test (val (local_form e)) hp).int hq
  refine ⟨hi,?_⟩
  rw [MovingTest.pair]
  refine (integral_prod_symm _ hi).trans ?_
  have hh (z) : (∫ s, (transverse q * R) (s,z) * (transverse p * f) (s,z)) =
      q z * p z * proj R f z := by
    rw [proj,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [Pi.mul_apply,transverse]
    ring
  change (∫ z, ∫ s, (transverse q * R) (s,z) * (transverse p*f) (s,z)) = 0
  simp only [hh,e.perp,mul_zero,integral_zero]

lemma potential_integrable (hp : compactLine p) :
    Integrable (fun x => Deformation.potential c W x * (transverse p*f) x ^ 2) := by
  obtain ⟨B,hB⟩ := Transverse.potential_linear e.planar.1 e.matched
  have hs := ModeWeak.continuous_potential (ModeWeak.coefficients e.planar e.matched e.direction).1
  have hi := (cut_form (reg e) (local_form e) hp).2.1.int_potential (hs.div_const 2) hB
  rw [region,integrableOn_univ] at hi
  simpa only [jet,show ∀ x y : ℝ, 2 * (x/2 * y) = x*y from fun _ _ => by ring]
    using hi.const_mul (2:ℝ)

def load (c : Cells) (W f : Field) (k : ℝ) : Field :=
  fun x => (Deformation.potential c W x + k) * f x

lemma load_int (hp : compactLine p) :
    Integrable (load c W f k * (transverse (p*p)*f)) := by
  have hm : MemLp (transverse p*f) 2 := cut_mem (val (local_form e)) hp
  refine ((potential_integrable e hp).add (hm.integrable_sq.const_mul k)).congr ?_
  filter_upwards with x
  simp only [load,Pi.mul_apply,Pi.add_apply,transverse]
  ring

end Tangential.LevelEnergy
