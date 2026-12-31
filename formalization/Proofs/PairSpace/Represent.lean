module
public import Proofs.PairSpace.Domain

/-! Pass between the original representative pairs and the closed subspace. -/
@[expose] public noncomputable section
namespace Tangential.PairSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}


instance innerSpace : InnerProductSpace ℝ (space b) :=
  @Submodule.innerProductSpace ℝ (Pair g) _ _ _ (space b)

def front (b : Setup g h R) : space b →L[ℝ] graph g.Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (space b).subtypeL

def back (b : Setup g h R) : space b →L[ℝ] graph g.Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (space b).subtypeL

lemma size (x : space b) : ‖x‖^2 = ‖front b x‖^2 + ‖back b x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 x.val

structure Represents (x : space b) (w : Double) : Prop where
  first : Rep (front b x) w.1
  second : Rep (back b x) w.2

def pair (x : space b) : Double := (rep (front b x),rep (back b x))

lemma chosen (x : space b) : Represents x (pair x) := ⟨represents _,represents _⟩

lemma realize (b : Setup g h R) (hw : g.reflectedD h R w) : ∃ x : space b, Represents x w := by
  obtain ⟨l,hl⟩ := encode hw.1
  obtain ⟨r,hr⟩ := encode hw.2.1
  exact ⟨⟨WithLp.toLp 2 (l,r),(member b (x:=WithLp.toLp 2 (l,r)) hl hr).mpr hw⟩,hl,hr⟩

lemma Represents.domain (hx : Represents x w) : g.reflectedD h R w :=
  (member b (x:=x.val) hx.first hx.second).mp x.property

lemma Represents.add (hx : Represents x w) (hy : Represents y v) :
    Represents (x+y) (w+v) :=
  ⟨by rw [map_add]; exact hx.first.add hy.first,by rw [map_add]; exact hx.second.add hy.second⟩

lemma Represents.smul (hx : Represents x w) (a : ℝ) : Represents (a • x) (a • w) :=
  ⟨by rw [map_smul]; exact hx.first.smul _,by rw [map_smul]; exact hx.second.smul _⟩

lemma combine {X : Fin n → space b} {W : Fin n → Double}
    (hx : ∀ i, Represents (X i) (W i)) (z : Fin n → ℝ) :
    Represents (RayMin.part X z) (∑ i, z i • W i) := by
  suffices hh : ∀ S : Finset (Fin n), Represents (∑ i ∈ S, z i • X i)
      (∑ i ∈ S, z i • W i) from hh Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using (chosen (0 : space b)).smul 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((hx i).smul _).add ih

end Tangential.PairSpace
