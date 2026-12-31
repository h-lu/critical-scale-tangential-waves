module
public import Proofs.PhaseModel.Result
public import Proofs.PhasePath.Lead

/-! The change between normalized and physical action disks at positive slope. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def length (g : Geometry) (p : Point) := scale g (base p)
def unitBand (g : Geometry) (c : Cells) :=
  {p : Point | 0 < slope g (base p) ∧ action p.2.2 < c.jMax}
def down (g : Geometry) (p : Point) := place (base p) (localZ g p)
def up (g : Geometry) (p : Point) := place (base p) (amp g (base p) • p.2.2)

lemma square (hp : 0 < slope g (base p)) : length g p ^ 2 = amp g (base p) :=
  third_sq hp

lemma fourth (hp : 0 < slope g (base p)) : length g p ^ 4 = power g (base p) := by
  rw [show 4 = 2*2 from rfl,pow_mul,square hp]
  exact twoThirds_sq hp

lemma length_pos (hp : 0 < slope g (base p)) : 0 < length g p := third_pos hp

lemma spin_scale (α r : ℝ) (Z : Pt) : spin α (r • Z) = r • spin α Z := by
  simp only [spin,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  congr 1 <;> ring

lemma down_sweep (g : Geometry) (p : Point) (α : ℝ) :
    down g (sweep p α) = sweep (down g p) α := by
  simp only [down,place,base,localZ,sweep,spin_scale]

lemma up_sweep (g : Geometry) (p : Point) (α : ℝ) :
    up g (sweep p α) = sweep (up g p) α := by
  simp only [up,place,base,sweep,spin_scale]

lemma down_up (hp : 0 < slope g (base p)) : down g (up g p) = p := by
  have ha : amp g (base p) ≠ 0 := (twoThirds_pos hp).ne'
  change place (base p) ((amp g (base p))⁻¹ • (amp g (base p) • p.2.2)) = p
  rw [inv_smul_smul₀ ha]
  rfl

lemma up_down (hp : 0 < slope g (base p)) : up g (down g p) = p := by
  have ha : amp g (base p) ≠ 0 := (twoThirds_pos hp).ne'
  change place (base p) (amp g (base p) • ((amp g (base p))⁻¹ • p.2.2)) = p
  rw [smul_inv_smul₀ ha]
  rfl

lemma down_action (hp : 0 < slope g (base p)) :
    action (down g p).2.2 = action p.2.2 / length g p ^ 4 := by
  rw [fourth hp]
  exact localZ_action hp

lemma down_mem (hp : p ∈ band g c) : down g p ∈ unitBand g c := by
  refine ⟨hp.1,?_⟩
  change action (localZ g p) < _
  rw [localZ_action hp.1]
  exact hp.2

lemma up_mem (hp : p ∈ unitBand g c) : up g p ∈ band g c := by
  refine ⟨hp.1,?_⟩
  change action (up g p).2.2 / power g (base (up g p)) < _
  rw [← fourth (g:=g) (p:=up g p) hp.1,← down_action (p:=up g p) hp.1,down_up hp.1]
  exact hp.2

lemma unit_domain (hg : g.Admissible) (c : Cells) : DiskDomain c (unitBand g c) := by
  have hs : Continuous (fun p : Point => slope g (base p)) :=
    (slope_smooth hg).continuous.comp (show Continuous base by unfold base; fun_prop)
  exact ⟨(isOpen_lt continuous_const hs).inter
    ((open_domain c).preimage (show Continuous (fun p : Point => p.2.2) by fun_prop)),
    fun p hp a => ⟨hp.1,(spin_act a _).trans_lt hp.2⟩,fun _ hp => hp.2⟩

end Tangential.PhaseScale
