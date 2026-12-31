module
public import Proofs.PhaseScale.Place

/-! Changes of scale for the right hand sides, the corrections and the leading upper state. -/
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

def restore (g : Geometry) (u : Data) : Data :=
  fun p s => length g p ^ 2 * u (down g p) (length g p * s)
def speedUp (g : Geometry) (m : Point → ℝ) := fun p => length g p * m (down g p)
def normalize (g : Geometry) (u : Data) : Data :=
  fun p s => (length g p ^ 4)⁻¹ * u (up g p) ((length g p)⁻¹ * s)
def divide (g : Geometry) (m : Point → ℝ) :=
  fun p => (length g p ^ 4)⁻¹ * m (up g p)
def upper (g : Geometry) (c : Cells) := restore g (stretchLine c.upper)
def principal (g : Geometry) (c : Cells) (p : Point) := g.Kpath c (p.1,p.2.1,action p.2.2)

include hg

lemma length_smooth (hp : 0 < slope g (base p)) : ContDiffAt ℝ ∞ (length g) p :=
  (scale_smooth hg hp).comp p (f:=base) (by unfold base; fun_prop)

lemma contract (c : Cells) :
    PhaseJoint.Change (band g c) (unitBand g c) (down g) (length g) := by
  refine ⟨open_band hg c,fun _ => down_mem,?_,fun _ hp => length_smooth hg hp.1,
    fun _ hp => length_pos hp.1⟩
  intro p hp
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
    (localZ_smooth hg hp))

lemma expand (c : Cells) :
    PhaseJoint.Change (unitBand g c) (band g c) (up g) (fun p => (length g p)⁻¹) := by
  refine ⟨(unit_domain hg c).opened,fun _ => up_mem,?_,
    fun _ hp => (length_smooth hg hp.1).inv (length_pos hp.1).ne',
    fun _ hp => inv_pos.mpr (length_pos hp.1)⟩
  intro p hp
  have ha : ContDiffAt ℝ ∞ (fun p => amp g (base p)) p :=
    (amp_smooth hg hp.1).comp p (f:=base) (by unfold base; fun_prop)
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
    (ha.smul (by fun_prop)))

lemma restore_family (hf : Family (unitBand g c) u) :
    Family (band g c) (restore g u) :=
  ((contract hg c).family hf).scale (k:=fun p => length g p ^ 2)
    (fun _ hp => (length_smooth hg hp.1).pow 2)

lemma upper_mul (hf : Family (band g c) u) (hc : IsUpper c.upper) :
    Family (band g c) (upper g c * u) := by
  have hh := restore_family hg (((expand hg c).family hf).upper hc)
  refine hh.congr fun p hp => ?_
  funext s
  change length g p ^ 2 * (c.upper (length g p*s) *
    u (up g (down g p)) ((length g p)⁻¹ * (length g p*s))) =
      length g p ^ 2 * c.upper (length g p*s) * u p s
  rw [up_down hp.1,inv_mul_cancel_left₀ (length_pos hp.1).ne',mul_assoc]

lemma normalize_family (hf : Family (band g c) u) :
    Family (unitBand g c) (normalize g u) :=
  ((expand hg c).family hf).scale (k:=fun p => (length g p ^ 4)⁻¹)
    (fun _ hp => ((length_smooth hg hp.1).pow 4).inv (pow_ne_zero _ (length_pos hp.1).ne'))

lemma speed_basic (hm : Basic (unitBand g c) m) : Basic (band g c) (speedUp g m) := by
  refine ⟨fun p hp => (length_smooth hg hp.1).mul
    ((hm.smooth _ (down_mem hp)).comp p ((contract hg c).smooth _ hp)),fun p hp α => ?_⟩
  rw [speedUp,speedUp,down_sweep,hm.inv _ (down_mem hp)]
  rfl

lemma divide_target (hm : Target (band g c) m) : Target (unitBand g c) (divide g m) := by
  refine ⟨⟨fun p hp => (((length_smooth hg hp.1).pow 4).inv
    (pow_ne_zero _ (length_pos hp.1).ne')).mul
      ((hm.smooth _ (up_mem hp)).comp p ((expand hg c).smooth _ hp)),fun p hp α => ?_⟩,
    fun p hp hz => ?_⟩
  · rw [divide,divide,up_sweep,hm.inv _ (up_mem hp)]; rfl
  have ht : PhaseScalar.level (up g p) = 0 := level_zero.mpr (by
    simp only [up,place,level_zero.mp hz,smul_zero])
  rw [divide,hm.zero _ (up_mem hp) ht,mul_zero]

end Tangential.PhaseScale
