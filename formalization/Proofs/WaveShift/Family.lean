module
public import Proofs.WaveShift.Source

/-! The localized polynomial equation for a phase-dependent Neumann field. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

open WaveLocal WaveOps WaveResidual
variable {g : Geometry} {F₀ u₀ : ℝ → Field} {s₁ s₂ : Field}

structure Family (g : Geometry) (F₀ u₀ : ℝ → Field) (s₁ s₂ : Field) where
  geo : g.Admissible
  field : ℝ → graph g.Ω
  rhs : ℝ → H g.Ω
  curve : ContDiff ℝ ∞ field
  load : ContDiff ℝ ∞ rhs
  smooth : Joint F₀
  linear : ContDiffOn ℝ ∞ s₁ g.closed
  quadratic : ContDiffOn ℝ ∞ s₂ g.closed
  eq : ∀ t, Poisson (field t) (rhs t)
  value : ∀ t, ⇑(J g.Ω (field t)) =ᵐ[μ g.Ω] u₀ t
  cont : ∀ t, ContinuousOn (u₀ t) g.closed
  law : ∀ t, ⇑(rhs t) =ᵐ[μ g.Ω] poly (F₀ t) s₁ s₂ (u₀ t)

namespace Family
variable (d : Family g F₀ u₀ s₁ s₂) (h : Patch g.Ω c O)

def localField (hc : Cut O η) (t : ℝ) : V := localize d.geo.isOpen h hc (d.field t)
def localLoad (hc : Cut O η) (t : ℝ) : M := pull d.geo.isOpen h hc (d.rhs t)
def flatJet (c : Shear) (t : ℝ) := c.lift (Wall.rep (d.field t))
def flatRhs (c : Shear) (t : ℝ) : Field := ⇑(d.rhs t) ∘ c.φ

include h in
lemma data (t : ℝ) :
    Flat.Data (c.dom g.Ω) O c.a (d.flatJet c t) (d.flatRhs c t) :=
  h.data d.geo.isOpen (Wall.represents _).form (Lp.memLp _)
    ((poisson_iff (Wall.represents _) EventuallyEq.rfl).mp (d.eq t))

include h in
lemma flat_law (t : ℝ) : Flat.Law O (d.flatJet c t).1 (d.flatRhs c t)
    (F₀ t ∘ c.φ) (s₁ ∘ c.φ) (s₂ ∘ c.φ) :=
  h.law d.geo.isOpen (show Polynomial g.Ω (Wall.rep (d.field t)) (d.rhs t) (F₀ t) s₁ s₂ from
    ⟨(d.smooth.at_phase t).contDiffOn,d.linear,d.quadratic,
      (d.law t).trans (poly_congr _ _ _ (d.value t).symm)⟩)

lemma rep (hc : Cut O η) (t : ℝ) :
    Rep (d.localField h hc t) (chop η (d.flatJet c t)) :=
  local_rep d.geo.isOpen h hc (Wall.represents _)

lemma load_rep (hc : Cut O η) (t : ℝ) :
    ⇑(d.localLoad h hc t) =ᵐ[μ Flat.D] η*d.flatRhs c t :=
  pull_ae d.geo.isOpen h hc EventuallyEq.rfl

lemma problem (hc : Cut O η) (hd : Cut O ζ) (hp : Padded η ζ) (t : ℝ) :
    Problem c.a (d.localField h hc t)
      (ordinary c.a hc (d.localField h hd t) (d.localLoad h hc t))
      (gx c.a hc (d.localField h hd t)) (gy c.a hc (d.localField h hd t)) := by
  have he := d.data h t
  have hw := d.rep h hc t
  rw [← chop_chop _ hc hp] at hw
  exact Flat.problem h.opened hc (d.rep h hd t) hw (d.load_rep h hc t)
    (he.patch.localize hc hp he.weak)

lemma load_smooth (hc : Cut O η) : ContDiff ℝ ∞ (d.localLoad h hc) :=
  (pull d.geo.isOpen h hc).contDiff.comp d.load

lemma field_smooth (hc : Cut O η) : ContDiff ℝ ∞ (d.localField h hc) :=
  (localize d.geo.isOpen h hc).contDiff.comp d.curve

include d in
lemma pull_smooth (c : Shear) : Joint (fun t => F₀ t ∘ c.φ) :=
  ContDiff.comp d.smooth (f:=fun p : ℝ × Pt => (p.1,c.φ p.2))
    (contDiff_fst.prodMk (c.direct.comp contDiff_snd))

end Family

end Tangential.WaveShift
