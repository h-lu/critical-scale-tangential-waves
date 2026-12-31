module
public import Proofs.PairSpace.Kernel

/-! Strict min-max directions in the two equivalent descriptions of the form domain. -/
@[expose] public noncomputable section
namespace Tangential.PairMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}


def below (b : Setup g h R) (S : Wall.System g h u) (η a : ℝ) (x : space b) :=
  0 < ‖injection b η x‖^2 ∧ PairSpace.energy b S η x x < (a + S.offset) * ‖injection b η x‖^2

lemma strict_shift {A M Q N c a : ℝ} (h : M = N) (e : A = Q + c * N) :
    (0 < N ∧ Q < a * N) ↔ 0 < M ∧ A < (a + c) * M := by
  rw [h,e,add_mul,add_lt_add_iff_right]

lemma pass_iff (S : Wall.System g h u) (hx : Represents x w) (hη : η ∈ Icc (0:ℝ) 1) :
    Pass g h u R η a w ↔ below b S η a x := by
  exact (and_iff_right hx.domain).trans (strict_shift (hx.mass hη) (hx.energy_eq S η))

lemma directions (b : Setup g h R) (S : Wall.System g h u) (hη : η ∈ Icc (0:ℝ) 1) :
    Directions ℝ (Pass g h u R η a) n ↔ Directions ℝ (below b S η a) n := by
  constructor
  · intro hv
    obtain ⟨V,hV,hc⟩ := basis_test hv
    choose X hX using fun i => realize b (hV i).1
    exact ⟨X,fun z hz => (pass_iff S (combine hX z) hη).mp (hc z hz)⟩
  · rintro ⟨X,hX⟩
    exact ⟨fun i => PairSpace.pair (X i),fun z hz =>
      (pass_iff S (combine (fun i => chosen (X i)) z) hη).mpr (hX z hz)⟩

end Tangential.PairMode
