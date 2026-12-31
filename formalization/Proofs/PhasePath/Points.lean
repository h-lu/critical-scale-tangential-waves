module
public import Proofs.PhaseJoint.Pull
public import Proofs.Interface.Range

/-! The parameter domain of the phase path and its compact fundamental pieces. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

abbrev Point := ℝ × ℝ × Pt
abbrev Data := Point → Line

def split : WPoint ≃ₗᵢ[ℝ] (Point × ℝ) where
  toFun x := ((x.1,x.2.1,x.2.2.2),x.2.2.1)
  invFun z := (z.1.1,z.1.2.1,z.2,z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change max (max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2.2‖)) ‖x.2.2.1‖ =
      max ‖x.1‖ (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))
    rw [max_assoc,max_assoc,max_comm ‖x.2.2.2‖]

def write (u : Data) : Profile := (Function.uncurry u) ∘ split
def zone (I : ℝ) := {p : Point | p.1 ∈ Icc 0 1 ∧ action p.2.2 ≤ I}
def piece (g : Geometry) (I : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc 0 g.ell ×ˢ {Z : Pt | action Z ≤ I}
def sectionK (g : Geometry) (I : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc 0 g.ell ×ˢ Icc 0 I
def band (g : Geometry) (c : Cells) :=
  {p : Point | 0 < g.slopePath p.1 p.2.1 ∧
    action p.2.2 / fourThirds (g.slopePath p.1 p.2.1) < c.jMax}

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

lemma value (u : Data) (ρ y s : ℝ) (Z : Pt) : write u (ρ,y,s,Z) = u (ρ,y,Z) s := rfl

lemma compact_disk (I : ℝ) : IsCompact {Z : Pt | action Z ≤ I} := by
  refine (isCompact_closedBall (0:Pt) (√(2*I))).of_isClosed_subset
    (isClosed_le (continuous_iff_continuousAt.mpr fun Z => (act_analytic Z).continuousAt)
      continuous_const) ?_
  intro Z hz
  change dot2 Z Z / 2 ≤ I at hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold dot2 at hz
  refine max_le (le_sqrt_of_sq_le ?_) (le_sqrt_of_sq_le ?_) <;> rw [sq_abs]
  · nlinarith only [hz,sq_nonneg Z.2]
  · nlinarith only [hz,sq_nonneg Z.1]

lemma compact_piece (g : Geometry) (I : ℝ) : IsCompact (piece g I) :=
  isCompact_Icc.prod (isCompact_Icc.prod (compact_disk _))

lemma compactK (g : Geometry) (I : ℝ) : IsCompact (sectionK g I) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma piece_zone : piece g I ⊆ zone I := fun _ hp => ⟨hp.1,hp.2.2⟩
lemma pieceK_range : sectionK g I ⊆ kRange I := fun _ hp => ⟨hp.1,hp.2.2⟩
lemma in_zone (hx : x ∈ wRange I) : (split x).1 ∈ zone I := hx

lemma zone_band (h : ActionData c F P) (hg : g.Admissible) (hi : I₀ < g.Imax c) :
    zone I₀ ⊆ band g c := by
  intro p hp
  exact ⟨hg.slope_pos hp.1 _,(hg.path_action h hp.1 p.2.1
    ⟨act p.2.2,hp.2.trans_lt hi⟩).2⟩

end Tangential.PhasePath
