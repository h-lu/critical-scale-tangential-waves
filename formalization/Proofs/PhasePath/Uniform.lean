module
public import Proofs.PhasePath.Points

/-! Periodic reduction of all Fréchet estimates to the compact base, in the exact profile coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

def yShift (g : Geometry) : WPoint := (0,g.ell,0,0)
def kShift (g : Geometry) : KPoint := (0,g.ell,0)
def translated (g : Geometry) (p : Point) : Point := (p.1,p.2.1+g.ell,p.2.2)

structure Regular (g : Geometry) (c : Cells) (u : Data) : Prop where
  family : Family (band g c) u
  periodic : ∀ p, u (translated g p) = u p

lemma periodic_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    {f : E → ℝ} (h : Function.Periodic f v) (m : ℕ) :
    Function.Periodic (iteratedFDeriv ℝ m f) v := by
  intro x
  rw [← iteratedFDeriv_comp_add_right,show (fun y => f (y+v)) = f from funext h]

lemma reduce {T : Type*} {f : ℝ → T} (h : Function.Periodic f g.ell)
    (hg : g.Admissible) (y : ℝ) :
    ∃ t ∈ Icc 0 g.ell, f t = f y := by
  have hh := h.image_Icc hg.length 0
  rw [zero_add] at hh
  exact (hh.symm ▸ mem_range_self y : f y ∈ f '' Icc 0 g.ell)

lemma Regular.period (h : Regular g c u) : Function.Periodic (write u) (yShift g) := by
  rintro ⟨ρ,y,s,Z⟩
  simpa only [yShift,Prod.mk_add_mk,add_zero,value] using!
    (show u (ρ,y+g.ell,Z) s = u (ρ,y,Z) s from congrFun (h.periodic (ρ,y,Z)) s)

variable (h : ActionData c F P) (hg : g.Admissible) (hi : I₀ < g.Imax c)

include h hg hi in
lemma Regular.smooth (hu : Regular g c u) (hx : x ∈ wRange I₀) :
    ContDiffAt ℝ ∞ (write u) x :=
  (PhaseJoint.smoothAt hu.family (zone_band h hg hi (in_zone hx))
    (split x).2).comp x split.contDiff.contDiffAt

include h hg hi in
lemma Regular.bound (hu : Regular g c u) (ha : 0 < a) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ wRange I₀,
      exp (a*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (write u) x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := PhaseJoint.compact hu.family (compact_piece g I₀)
    (piece_zone.trans (zone_band h hg hi)) m ha
  refine ⟨B,hB,?_⟩
  rintro ⟨ρ,y,s,Z⟩ hx
  have hp : Function.Periodic (fun y => iteratedFDeriv ℝ m (write u) (ρ,y,s,Z)) g.ell := by
    intro y
    simpa only [yShift,Prod.mk_add_mk,add_zero] using periodic_deriv hu.period m (ρ,y,s,Z)
  obtain ⟨t,ht,he⟩ := reduce hp hg y
  dsimp only at he ⊢
  rw [← he,write,split.norm_iteratedFDeriv_comp_right]
  exact hb (ρ,t,Z) ⟨hx.1,ht,hx.2⟩ s

lemma reduceK (hg : g.Admissible) (hp : Function.Periodic K (kShift g))
    (m : ℕ) (hq : q ∈ kRange I) :
    ∃ r ∈ sectionK g I, iteratedFDeriv ℝ m K r = iteratedFDeriv ℝ m K q := by
  have hh : Function.Periodic (fun y => iteratedFDeriv ℝ m K (q.1,y,q.2.2)) g.ell := by
    intro y
    simpa only [kShift,Prod.mk_add_mk,add_zero] using periodic_deriv hp m (q.1,y,q.2.2)
  obtain ⟨t,ht,he⟩ := reduce hh hg q.2.1
  exact ⟨(q.1,t,q.2.2),⟨hq.1,ht,hq.2⟩,he⟩

lemma boundK (hg : g.Admissible) (hp : Function.Periodic K (kShift g))
    (hs : ∀ q ∈ kRange I, ContDiffAt ℝ ∞ K q) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ kRange I, ‖iteratedFDeriv ℝ m K q‖ ≤ B := by
  obtain ⟨B,hb⟩ := (compactK g I).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ m K) (fun q hq =>
      ((hs q (pieceK_range hq)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  refine ⟨|B|+1,by positivity,fun q hq => ?_⟩
  obtain ⟨r,hr,he⟩ := reduceK hg hp m hq
  rw [← he]
  exact (hb r hr).trans ((le_abs_self _).trans (lt_add_one _).le)

end Tangential.PhasePath
