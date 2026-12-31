module
public import Proofs.PhaseUpper.Inputs
public import Proofs.PhasePath.Margin

/-! Smooth action coordinates for invariant coefficients, with periodicity on the entire extended line. -/
@[expose] public noncomputable section
namespace Tangential.PhaseUpper
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhasePath PhaseScale PhaseLaw PhaseStep
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A : ℝ → Field} {f : ℕ → Field} {u : Field} {n i j : ℕ}

open PhaseScalar PhaseDisk

def toSpeed (p : Point) : KPoint := (p.1,p.2.1,PhaseScalar.level p)
def atZero (q : KPoint) : Point := (q.1,q.2.1,polar q.2.2 0)
def permute (q : KPoint) : ℝ × Pt := (q.2.2,q.1,q.2.1)

variable {k : Point → ℝ} {K : Speed} {q : KPoint} {I : ℝ}

lemma to_at (hq : 0 ≤ q.2.2) : toSpeed (atZero q) = q := by
  simp only [toSpeed,atZero,PhaseScalar.level,act_eq hq]

lemma in_range (hp : p ∈ zone I) : toSpeed p ∈ kRange I :=
  ⟨hp.1,level_nonneg p,hp.2⟩

lemma in_disk (hq : q ∈ kRange I) : atZero q ∈ zone I :=
  ⟨hq.1,by rw [atZero,act_eq hq.2.1]; exact hq.2.2⟩

structure Rep (g : Geometry) (c : Cells) (k : Point → ℝ) (K : Speed) : Prop where
  equal : ∀ p ∈ band g c, K (toSpeed p) = k p
  smooth : ∀ q, 0 ≤ q.2.2 → atZero q ∈ band g c → ContDiffAt ℝ ∞ K q
  periodic : Function.Periodic K (kShift g)

variable {d : ℝ × Pt → ℝ}

lemma lift_smooth (hk : Freq g c k)
    (hd : PhaseEven.Descent (axisSet (band g c)) (ray k) d)
    (hq : 0 ≤ q.2.2) (hp : atZero q ∈ band g c) :
    ContDiffAt ℝ ∞ d (permute q) := by
  change ContDiffAt ℝ ∞ d (q.2.2,(q.1,q.2.1))
  rcases hq.eq_or_lt with h0|h0
  · rw [← h0]
    apply hd.center
    have he : atZero q = place (q.1,q.2.1) 0 := by
      simp [atZero,place,← h0,polar]
    rwa [he] at hp
  apply hd.positive h0
  have hm : line (√(2*q.2.2),q.1,q.2.1) ∈ band g c := by rw [line_polar]; exact hp
  exact (hk.smooth _ hm).comp _ line_smooth.contDiffAt

lemma represent (hg : g.Admissible) (hk : Freq g c k) : ∃ K, Rep g c k K := by
  obtain ⟨d,hd⟩ := hk.toBasic.descent (open_band hg c)
  refine ⟨d ∘ permute,fun _ hp => hk.toBasic.value hd hp,fun q hq hp => ?_,?_⟩
  · exact (lift_smooth hk hd hq hp).comp q
      (show ContDiffAt ℝ ∞ permute q by unfold permute; fun_prop)
  rintro ⟨ρ,y,j⟩
  simp only [Function.comp_apply,kShift,Prod.mk_add_mk,add_zero,permute]
  apply hd.equal
  · exact translate_mem hg (ρ,y,0) c
  exact fun r => hk.periodic (ρ,y,(r,0))

variable (h : ActionData c F P) (hg : g.Admissible) (hi : I < g.Imax c)
include h hg hi

lemma Rep.reg (hr : Rep g c k K) (hq : q ∈ kRange I) : ContDiffAt ℝ ∞ K q :=
  hr.smooth q hq.2.1 (zone_band h hg hi (in_disk hq))

lemma Rep.read (hr : Rep g c k K) (hq : q ∈ kRange I) : K q = k (atZero q) := by
  rw [← hr.equal _ (zone_band h hg hi (in_disk hq)),to_at hq.2.1]

end Tangential.PhaseUpper
