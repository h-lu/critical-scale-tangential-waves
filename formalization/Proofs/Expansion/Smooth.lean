module
public import Proofs.Expansion.Cancel

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {δ : ℝ} {F : Data} {f : Field} {n : ℕ}

def All (δ : ℝ) (F : Data) := ∀ n, Higher (Series δ) n F

lemma All.reg (h : All δ F) : ∀ t, ContDiff ℝ ∞ (F t) := (h 0).1
lemma All.series (h : All δ F) : Series δ F := (h 0).2
lemma All.x (h : All δ F) : All δ (Dx F) := fun n => (h (n+1)).2.1
lemma All.y (h : All δ F) : All δ (Dy F) := fun n => (h (n+1)).2.2

lemma All.next (h : All δ F) (hd : 0 < δ) (he : First F f) :
    Differentiable ℝ f ∧ First (Dx F) (dx f) ∧ First (Dy F) (dy f) :=
  derivatives hd h.reg he h.x.series h.y.series

lemma All.smooth (h : All δ F) (hd : 0 < δ) (he : First F f) : ContDiff ℝ ∞ f := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F f with
  | zero => simpa using (h.next hd he).1.continuous
  | succ n ih =>
    obtain ⟨hdif,hx,hy⟩ := h.next hd he
    have h₁ := ih h.x hx
    have h₂ := ih h.y hy
    have hc : fderiv ℝ f = differential (dx f) (dy f) := funext fun p => (actual hdif p).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,hc]
    exact ⟨hdif,by simp,(h₁.smul contDiff_const).add (h₂.smul contDiff_const)⟩

lemma All.tail (h : All δ F) (hd : 0 < δ) (he : First F f) : All δ (rem F f) := by
  intro n
  induction n generalizing F f with
  | zero =>
    exact ⟨fun t => ((h.reg t).sub (h.smooth hd he)).const_smul t⁻¹,(h.series.tail hd he).2⟩
  | succ n ih =>
    obtain ⟨hdif,hx,hy⟩ := h.next hd he
    have h₁ : Dx (rem F f) = rem (Dx F) (dx f) := by
      funext t
      rw [Dx,rem,dx_smul,dx_sub ((h.reg t).differentiable (by simp)) hdif]
      rfl
    have h₂ : Dy (rem F f) = rem (Dy F) (dy f) := by
      funext t
      rw [Dy,rem,dy_smul,dy_sub ((h.reg t).differentiable (by simp)) hdif]
      rfl
    refine ⟨ih h he,?_,?_⟩
    · change Higher _ _ (Dx _)
      rw [h₁]
      exact ih h.x hx
    change Higher _ _ (Dy _)
    rw [h₂]
    exact ih h.y hy

lemma All.first_mixed (h : All δ F) (hd : 0 < δ) (he : First F f) (i j : ℕ) :
    First (fun t => mixed (F t) i j) (mixed f i j) := by
  have hx (n : ℕ) {F : Data} {f : Field} (h : All δ F) (he : First F f) :
      First (fun t => dx^[n] (F t)) (dx^[n] f) := by
    induction n generalizing F f with
    | zero => exact he
    | succ n ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.x (h.next hd he).2.1
  simp only [mixed_eq]
  induction j generalizing F f with
  | zero => exact hx _ h he
  | succ j ih =>
    simp only [Function.iterate_succ_apply]
    exact ih h.y (h.next hd he).2.2

lemma All.growth (h : All δ F) (hd : 0 < δ) (he : First F f) (i j : ℕ) :
    Growth (mixed f i j) :=
  ((h (i+j)).mixed.tail hd (h.first_mixed hd he i j)).1

end Tangential.Wall.Expansion
