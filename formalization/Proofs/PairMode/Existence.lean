module
public import Proofs.PairMode.One

/-! Normalized solutions at every index including the physical endpoint. -/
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


structure UnitMode (b : Setup g h R) (S : Wall.System g h u) (η a : ℝ)
    (x : space b) : Prop where
  unit : ‖injection b η x‖^2 = 1
  eigen : PairSpace.Eigen b S η a x

lemma UnitMode.mode (hm : UnitMode b S η a x) (hη : η ∈ Icc (0:ℝ) 1) :
    g.reflectedMode h u R η a (PairSpace.pair x) :=
  ((chosen x).mode S hη).mpr ⟨hm.unit.symm ▸ zero_lt_one,hm.eigen⟩

lemma UnitMode.value (hm : UnitMode b S η a x) :
    PairSpace.energy b S η x x = a + S.offset :=
  (hm.eigen x).trans (by rw [real_inner_self_eq_norm_sq,hm.unit,mul_one])

lemma physical (d : Family g h u R) (n : ℕ) :
    ∃ x : space d.tube, UnitMode d.tube d.S 1 (g.reflectedLevel h u R 1 (n+1)) x := by
  obtain ⟨x,hx⟩ := test d n
  rw [d.endpoint n,d.r.level n]
  refine ⟨x,?_,one_eigen (hx.symm ▸ d.r.eigen n)⟩
  apply (one_sq x).trans
  change ‖J g.Ω (front d.tube x)‖^2 = 1
  rw [hx,d.r.mass,d.r.basis.orthonormal.1,one_pow]

lemma attain (d : Family g h u R) (hη : η ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ x : space d.tube, UnitMode d.tube d.S η (g.reflectedLevel h u R η (n+1)) x := by
  rcases hη.2.eq_or_lt with rfl | ht
  · exact physical d n
  obtain ⟨X,l,p⟩ := exists_row d ⟨hη.1,ht⟩ n
  refine ⟨X 0,?_,fun y => ?_⟩
  · simpa [real_inner_self_eq_norm_sq] using p.pair 0 0
  · exact (p.eigen 0 y).trans (congrArg (· * ⟪injection d.tube η (X 0),injection d.tube η y⟫)
      (level hη p).symm)

end Tangential.PairMode
