module
public import Proofs.SelectStress.Correct

/-! The smooth trace of the actual upper state agrees on the support, and the stress repeats in arclength. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

def background (d : Built g c A I₀) (h : ℝ) : Field := d.coeff.T h ∘ slow h
def sheet (d : Built g c A I₀) (β h : ℝ) (f : Field) :=
  stressAt h β (metric d h) (background d h) (value d h f)
def change (d : Built g c A I₀) (β h : ℝ) (f : Field) :=
  source h β (metric d h) (background d h) (value d h f)
def read (d : Built g c A I₀) (β h : ℝ) (f : Field) : Line :=
  fun z => sumLine (sheet d β h f) (z/h)
def rate (d : Built g c A I₀) (β h : ℝ) (f : Field) : Line :=
  fun z => sumLine (change d β h f) (z/h)

lemma background_reg (d : Built g c A I₀) (h : ℝ) : ContDiff ℝ ∞ (background d h) :=
  (d.coeff.trace.series.reg h).comp (f:=slow h) (by unfold slow; fun_prop)

lemma applies (hh : d.Valid h) (ha : g.Solution h (A h)) (hf : Bounded g A B h f)
    (β y : ℝ) :
    Slab (1/√h) (sheet d β h f) ∧ Slab (1/√h) (change d β h f) ∧
      HasDerivAt (read d β h f) (rate d β h f y) y :=
  source_rule (metric_smooth hh) (background_reg d h)
    ⟨reg hh (hf.smooth d.geo ha),fun _ hx => gone hh hx _⟩
    (fun x => (metric_pos hh x).ne') hh.1 β y

lemma exact_residual (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, force (metric d h) (background d h) (value d h f) =
      defects d h f := by
  filter_upwards [PhaseTrace.localize d] with h hh f
  funext x
  rw [defects,force,force]
  rcases lt_or_ge |√h*x.2| 1 with hx|hx
  · have he : background d h x = state d h x :=
      (hh (PhaseReference.point (slow h x)) (hx.le.trans (by norm_num))).trans (state_eq d hx).symm
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,he]
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,
    (after d (show 1/2 < |√h*x.2| from lt_of_lt_of_le (by norm_num) hx) f).eq_of_nhds,
    Pi.zero_apply,mul_zero]

lemma repeats (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ β f, Function.Periodic (read d β h f) g.ell := by
  filter_upwards [d.valid,d.coeff.trace.periodic] with h hh ht β f y
  change sumLine _ ((y+g.ell)/h) = _
  rw [add_div]
  apply integral_congr_ae
  filter_upwards with s
  have hv (s) : Function.Periodic (fun t => value d h f (t,s)) (g.ell/h) := by
    intro t
    simp only [value,cut,raw,Pi.mul_apply,Function.comp_apply,WaveSpatial.position,
      CylPath.slide g hh.1,d.geo.frame.tube_period _ (h*t)]
  have h₁ : dx (value d h f) (y/h+g.ell/h,s) = dx (value d h f) (y/h,s) :=
    (hv s).deriv (y/h)
  have h₂ : dy (value d h f) (y/h+g.ell/h,s) = dy (value d h f) (y/h,s) :=
    congrArg (fun z : Line => deriv z s) (funext fun z => hv z (y/h))
  have hm : metric d h (y/h+g.ell/h,s) = metric d h (y/h,s) :=
    congrFun (CylPath.met_smooth d hh.1 1).2 (s,y/h)
  have hu : background d h (y/h+g.ell/h,s) = background d h (y/h,s) := by
    simp only [background,Function.comp_apply,slow,CylPath.slide g hh.1,ht]
  simp only [sheet,stressAt,moment,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,density,dilate,pot,
    momentum,Pi.div_apply,h₁,h₂,hm,hu,hv s (y/h)]

end Tangential.SelectStress
