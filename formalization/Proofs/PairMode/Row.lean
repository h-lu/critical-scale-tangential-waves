module
public import Proofs.PairMode.Directions

/-! The last member of the variational row realizes the frozen level with its full index. -/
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


abbrev Ordered (d : Family g h u R) (η : ℝ)
    (X : Fin (n+1) → space d.tube) (l : Fin (n+1) → ℝ) :=
  RayMin.Row (E:=space d.tube) (F:=Target g)
    (PairSpace.energy d.tube d.S η) (injection d.tube η) X l

lemma available (d : Family g h u R) (hη : η ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Directions ℝ (fun x => 0 < ‖injection d.tube η x‖^2) (n+1) := by
  obtain ⟨a,ha⟩ := d.nonempty n hη
  obtain ⟨X,hX⟩ := (directions d.tube d.S hη (a:=a) (n:=n+1)).mp ha
  exact ⟨X,fun z hz => (hX z hz).1⟩

lemma exists_row (d : Family g h u R) (hη : η ∈ Ico (0:ℝ) 1) (n : ℕ) :
    ∃ X l, Ordered (n:=n) d η X l :=
  RayMin.row (PairSpace.form d.tube d.S hη) (available d (Ico_subset_Icc_self hη) n)

variable {X : Fin (n+1) → space d.tube} {l : Fin (n+1) → ℝ}

lemma cuts_eq (hη : η ∈ Icc (0:ℝ) 1) (p : Ordered d η X l) :
    cuts g h u R n η = Ioi (l 0 - d.S.offset) := by
  ext a
  change Directions ℝ (Pass g h u R η a) (n+1) ↔ l 0 - d.S.offset < a
  rw [sub_lt_iff_lt_add]
  exact (directions d.tube d.S hη).trans p.strict

lemma level (hη : η ∈ Icc (0:ℝ) 1) (p : Ordered d η X l) :
    g.reflectedLevel h u R η (n+1) + d.S.offset = l 0 := by
  change sInf (cuts g h u R n η) + d.S.offset = l 0
  rw [cuts_eq hη p,csInf_Ioi,sub_add_cancel]

end Tangential.PairMode
