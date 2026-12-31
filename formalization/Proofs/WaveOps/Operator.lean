module
public import Proofs.WaveBorder.Estimate

/-! A fixed Hilbert space for the bordered equation via the Neumann resolvent of minus Laplacian plus one. -/
@[expose] public noncomputable section
namespace Tangential.WaveOps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi WaveBorder

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {U : Wall.System g h u} {X Y : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


abbrev Coord (S : Set Pt) := H S × ℝ

def graphOf (S : Set Pt) : Coord S →L[ℝ] graph S :=
  (Wall.inverse S).comp (ContinuousLinearMap.fst ℝ _ _)

def massOf (S : Set Pt) : Coord S →L[ℝ] H S := (J S).comp (graphOf S)

def scalar (S : Set Pt) : Coord S →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _

def unit (S : Set Pt) : Coord S →L[ℝ] H S := ContinuousLinearMap.fst ℝ _ _

def inject (S : Set Pt) : H S →L[ℝ] Coord S := ContinuousLinearMap.inl ℝ _ _

lemma mass_compact (d : Wall.Domain S) : IsCompactOperator (massOf S) :=
  d.compact_mass.comp_clm (graphOf S)

variable (a : Wall.Domain S)

section
variable [CompactSpace (↥(closure S))]

def includeC : Space S →L[ℝ] H S := ⟨a.includeMass,a.include_cont⟩
def readC : Coord S →L[ℝ] Space S := a.reader.comp (unit S)
def pair (p : H S) : Coord S →L[ℝ] ℝ := (innerSL ℝ p).comp (massOf S)

def prod : Space S →L[ℝ] Coord S →L[ℝ] H S :=
  (ContinuousLinearMap.compL ℝ (Coord S) (Space S) (H S) (includeC a)).comp
    (((ContinuousLinearMap.compL ℝ (Coord S) (Space S) (Space S)).flip (readC a)).comp
      (ContinuousLinearMap.mul ℝ (Space S)))

def border (h : ℝ) (V : Space S) (p : H S) : Coord S →L[ℝ] Coord S :=
  (h^2 • (unit S - massOf S) + prod a V - (scalar S).smulRight p).prod (pair p)

def square : Coord S →L[ℝ] Coord S →L[ℝ] Coord S :=
  (ContinuousLinearMap.compL ℝ (Coord S) (H S) (Coord S) (inject S)).comp
    ((prod a).comp (readC a))

lemma border_apply (h : ℝ) (V : Space S) (p : H S) (v : Coord S) :
    border a h V p v = (h^2 • (v.1 - massOf S v) + includeC a (V * readC a v) -
      v.2 • p,⟪p,massOf S v⟫) := rfl

lemma square_apply (v w : Coord S) :
    square a v w = (includeC a (readC a v * readC a w),0) := rfl

end

lemma inc_ae (f : Space S) : ⇑(includeC a f) =ᵐ[Wall.μ S] Wall.extend f :=
  a.ae_include f

lemma read_ae (v : Coord S) : ⇑(massOf S v) =ᵐ[Wall.μ S] Wall.extend (readC a v) :=
  a.reader_ae v.1

lemma inc_read (v : Coord S) : includeC a (readC a v) = massOf S v := a.readL_eq v.1

lemma product (f k : Space S) :
    ⇑(includeC a (f*k)) =ᵐ[Wall.μ S] Wall.extend f * Wall.extend k := by
  filter_upwards [inc_ae a (f*k),ae_restrict_mem a.opened.measurableSet] with p hp hs
  simp only [hp,extend_apply _ (subset_closure hs),Pi.mul_apply,ContinuousMap.mul_apply]

end Tangential.WaveOps
