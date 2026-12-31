module
public import Proofs.SmoothLimit.Basic

/-! Coordinate changes whose first derivatives have all local bounds, even when the origin moves to infinity. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

abbrev Maps := ℕ → Pt → Pt
def pull (A : Maps) (F : ℕ → Field) : ℕ → Field := fun n => F n ∘ A n
def first (A : Maps) : ℕ → Field := fun n p => (A n p).1
def second (A : Maps) : ℕ → Field := fun n p => (A n p).2
def Over (A : Maps) (F : ℕ → Field) := Limited (pull A F)

structure Moving (A : Maps) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (A n)
  xx : Bounded (fun n => dx (first A n))
  xy : Bounded (fun n => dy (first A n))
  yx : Bounded (fun n => dx (second A n))
  yy : Bounded (fun n => dy (second A n))

variable {A : Maps} {F : ℕ → Field}

lemma chain_x {u : Pt → Pt} {f : Field} (hf : Differentiable ℝ f) (hu : Differentiable ℝ u) :
    dx (f ∘ u) = (dx f ∘ u) * dx (Prod.fst ∘ u) + (dy f ∘ u) * dx (Prod.snd ∘ u) := by
  ext p
  have h := (slice_x hu.fst p).prodMk (slice_x hu.snd p)
  change HasDerivAt (fun s => u (s,p.2)) _ p.1 at h
  rw [show dx (f ∘ u) p = _ from ((hf (u p)).hasFDerivAt.comp_hasDerivAt p.1 h).deriv,
    Wall.gradient_apply (hf _)]
  rfl

lemma chain_y {u : Pt → Pt} {f : Field} (hf : Differentiable ℝ f) (hu : Differentiable ℝ u) :
    dy (f ∘ u) = (dx f ∘ u) * dy (Prod.fst ∘ u) + (dy f ∘ u) * dy (Prod.snd ∘ u) := by
  ext p
  have h := (slice_y hu.fst p).prodMk (slice_y hu.snd p)
  change HasDerivAt (fun s => u (p.1,s)) _ p.2 at h
  rw [show dy (f ∘ u) p = _ from ((hf (u p)).hasFDerivAt.comp_hasDerivAt p.2 h).deriv,
    Wall.gradient_apply (hf _)]
  rfl

lemma Moving.compose (h : Moving A) {m : ℕ} (hf : Higher (Over A) m F) :
    Higher Limited m (pull A F) := by
  induction m generalizing F with
  | zero => exact ⟨fun i => (hf.1 i).comp (h.smooth i),hf.2⟩
  | succ m ih =>
    refine ⟨ih hf.1,?_,?_⟩
    · simp only [pull,chain_x (hf.diff _) ((h.smooth _).differentiable (by simp))]
      exact Higher.add plus (Higher.mul plus times (ih hf.2.1) (h.xx m))
        (Higher.mul plus times (ih hf.2.2) (h.yx m))
    simp only [pull,chain_y (hf.diff _) ((h.smooth _).differentiable (by simp))]
    exact Higher.add plus (Higher.mul plus times (ih hf.2.1) (h.xy m))
      (Higher.mul plus times (ih hf.2.2) (h.yy m))

end Tangential.SmoothLimit

