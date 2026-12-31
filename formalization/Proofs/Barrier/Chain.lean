module
public import Proofs.Iteration.Answer

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {v : Line} {z : ℝ} {u : Field} {x : Pt} {F D G : Line}

lemma second_comp (hv : ContDiffAt ℝ 2 v z) (h₁ : ∀ t, HasDerivAt F (D t) t)
    (h₂ : ∀ t, HasDerivAt D (G t) t) :
    deriv (deriv (F ∘ v)) z = G (v z) * deriv v z ^ 2 + D (v z) * deriv (deriv v) z := by
  have he : deriv (F ∘ v) =ᶠ[𝓝 z] fun y => D (v y) * deriv v y := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    exact ((h₁ (v y)).comp y (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd : DifferentiableAt ℝ (deriv v) z :=
    ((hv.fderiv_right (m:=1) (by norm_num)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by norm_num)
  have hh := (((h₂ (v z)).comp z (hv.differentiableAt (by norm_num)).hasDerivAt).mul
    hd.hasDerivAt).deriv
  rw [he.deriv_eq]
  change deriv ((D ∘ v)*deriv v) z = _
  rw [hh,Function.comp_apply]
  ring

def gradSq (u : Field) (x : Pt) := dx u x ^ 2 + dy u x ^ 2

lemma gradSq_mag (u : Field) (x : Pt) : gradSq u x = mag (grad u x)^2 :=
  (mag_sq (grad u x)).symm

lemma lap_comp (hu : ContDiffAt ℝ 2 u x) (h₁ : ∀ t, HasDerivAt F (D t) t)
    (h₂ : ∀ t, HasDerivAt D (G t) t) :
    lap (F ∘ u) x = G (u x) * gradSq u x + D (u x) * lap u x := by
  have hx : dx (dx (F ∘ u)) x =
      G (u x) * dx u x ^ 2 + D (u x) * dx (dx u) x := second_comp (cdx hu) h₁ h₂
  have hy : dy (dy (F ∘ u)) x =
      G (u x) * dy u x ^ 2 + D (u x) * dy (dy u) x := second_comp (cdy' hu) h₁ h₂
  simp only [lap,Pi.add_apply,hx,hy,gradSq]
  ring

lemma out_comp {S : Set Pt} (hd : Domain S) (hx : x ∈ closure S)
    (hu : DifferentiableWithinAt ℝ u (closure S) x) (h₁ : ∀ t, HasDerivAt F (D t) t)
    (f : Field) : Iteration.Out S (F ∘ u) x f = D (u x) * Iteration.Out S u x f := by
  have he := (h₁ (u x)).comp_hasFDerivWithinAt x hu.hasFDerivWithinAt
  unfold Iteration.Out
  rw [he.fderivWithin (hd.unique _ hx)]
  rfl

end Tangential.Wall.Barrier
