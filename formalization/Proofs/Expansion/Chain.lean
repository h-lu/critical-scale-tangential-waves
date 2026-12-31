module
public import Proofs.Expansion.Covariant

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

open Rates
variable {g : Geometry} {F : Family} {h δ : ℝ}

def vx (g : Geometry) (i : Pt → ℝ) : Data :=
  inverse * coeffY (i ∘ deriv g.γ) + sCoord * coeffY (i ∘ deriv g.normal)
def vy (g : Geometry) (i : Pt → ℝ) : Data := coeffY (i ∘ g.normal)

lemma higher_v (hg : g.Admissible) {i : Pt → ℝ} (hi : ContDiff ℝ ∞ i)
    (δ : ℝ) (n : ℕ) : Higher (Laurent δ) n (vx g i) ∧ Higher (Laurent δ) n (vy g i) := by
  have a := higher_y δ n (hi.comp (contDiff_infty_iff_deriv.mp hg.smooth).2)
    (hg.periodic.deriv.comp i) hg.length
  have b := higher_y δ n (hi.comp (contDiff_infty_iff_deriv.mp hg.frame.normal_smooth).2)
    (hg.frame.n_period.deriv.comp i) hg.length
  have d := higher_const (k:=fun t => t⁻¹) (inverse_laurent δ) n
  exact ⟨Higher.add Laurent.add (higher_mul d a) (higher_mul (higher_s δ n) b),
    higher_y δ n (hi.comp hg.frame.normal_smooth) (hg.frame.n_period.comp i) hg.length⟩

lemma path_x (hg : g.Admissible) (h : ℝ) (p : Pt) :
    HasDerivAt (fun t => path g h (t,p.2))
      (h⁻¹ • deriv g.γ p.1 + p.2 • deriv g.normal p.1) p.1 :=
  ((hg.smooth.differentiable (by simp) _).hasDerivAt.const_smul h⁻¹).add
    ((hg.frame.normal_smooth.differentiable (by simp) _).hasDerivAt.const_smul p.2)

lemma path_y (g : Geometry) (h : ℝ) (p : Pt) :
    HasDerivAt (fun t => path g h (p.1,t)) (g.normal p.1) p.2 := by
  simpa only [one_smul] using! ((hasDerivAt_id' p.2).smul_const
    (g.normal p.1)).const_add (h⁻¹ • g.γ p.1)

def total (g : Geometry) (F : Family) (v : (Pt → ℝ) → Data) :=
  smoothTrace g (Jet.X F) * v Prod.fst + smoothTrace g (Jet.Y F) * v Prod.snd

lemma chain (hg : g.Admissible) (hF : Covariant g F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      total g F (vx g) h = dx (smoothTrace g F h) ∧
      total g F (vy g) h = dy (smoothTrace g F h) := by
  filter_upwards [hF,hF.agree hg,hF.x.agree hg,hF.y.agree hg] with h hf he hx hy
  obtain ⟨u,hu,hs⟩ := hf
  have hx' : ∀ y, Jet.X F h y = Blowup.lens (h⁻¹ • g.γ y) 1 (dx u) := by
    intro y
    rw [Jet.X,hs,Blowup.lens_x (hu.differentiable (by simp)),one_smul]
  have hy' : ∀ y, Jet.Y F h y = Blowup.lens (h⁻¹ • g.γ y) 1 (dy u) := by
    intro y
    rw [Jet.Y,hs,Blowup.lens_y (hu.differentiable (by simp)),one_smul]
  rw [he,trace_eq hs]
  constructor <;> funext p
  · have ht := hu.differentiable (by simp) (path g h p)
    have ha := ht.hasFDerivAt.comp_hasDerivAt p.1 (path_x hg h p)
    simp only [total,Pi.add_apply,Pi.mul_apply,hx,hy,trace_eq hx',trace_eq hy']
    refine Eq.trans ?_ ha.deriv.symm
    rw [Wall.gradient_apply ht]
    rfl
  have ht := hu.differentiable (by simp) (path g h p)
  have ha := ht.hasFDerivAt.comp_hasDerivAt p.2 (path_y g h p)
  simp only [total,Pi.add_apply,Pi.mul_apply,hx,hy,trace_eq hx',trace_eq hy']
  refine Eq.trans ?_ ha.deriv.symm
  rw [Wall.gradient_apply ht]
  rfl

end Tangential.Wall.Expansion
