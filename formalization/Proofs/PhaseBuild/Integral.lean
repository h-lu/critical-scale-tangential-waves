module
public import Proofs.PhaseBuild.Restriction
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-! Differentiation and bounds for the phase integral, including both endpoints in action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

lemma integral_deriv {K : Speed} (g : Geometry)
    (hk : ∀ y : ℝ, ContDiffAt ℝ ∞ K (ρ,y,I)) :
    IntervalIntegrable (fun y => freqDer K (ρ,y,I)) volume 0 g.ell ∧
    HasDerivAt (fun r => ∫ y in (0:ℝ)..g.ell, K (ρ,y,r))
      (∫ y in (0:ℝ)..g.ell, freqDer K (ρ,y,I)) I := by
  let G : Field := fun z => K (ρ,z.2,z.1)
  have hd (y : ℝ) : ContDiffAt ℝ 1 G (I,y) :=
    ((hk y).comp (I,y) (f:=fun p : Pt => (ρ,p.2,p.1)) (by fun_prop)).of_le (by simp)
  let U := {z | ContDiffAt ℝ 1 G z}
  have ho : IsOpen U := by simpa only [Nat.cast_one] using open_reg G 1
  have hs : ContDiffOn ℝ 1 G U := fun _ hz => ContDiffAt.contDiffWithinAt hz
  have hh : {I} ×ˢ uIcc 0 g.ell ⊆ U := by
    rintro ⟨r,y⟩ ⟨hr,_⟩
    change r = I at hr
    subst r
    exact hd _
  have he : (fun y => freqDer K (ρ,y,I)) =
      (fun y => fderiv ℝ G (I,y) (1,0)) := by
    funext y
    exact dx_eq (f:=G) (p:=(I,y)) ((hd y).differentiableAt one_ne_zero)
  rw [he]
  exact TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn ho hs hh

lemma integral_bounds {K : Speed} {B C : ℝ} (hg : g.Admissible)
    (hk : ∀ y : ℝ, ContDiffAt ℝ ∞ K (ρ,y,I))
    (hb : ∀ y : ℝ, freqDer K (ρ,y,I) ∈ Icc (-C) (-B)) :
    deriv (fun r => ∫ y in (0:ℝ)..g.ell, K (ρ,y,r)) I ∈ Icc (-C*g.ell) (-B*g.ell) := by
  obtain ⟨hi,hd⟩ := integral_deriv g hk
  rw [hd.deriv]
  have hl := intervalIntegral.integral_mono_on hg.length.le
    (intervalIntegrable_const (c:=-C)) hi (fun y _ => (hb y).1)
  have hu := intervalIntegral.integral_mono_on hg.length.le hi
    (intervalIntegrable_const (c:=-B)) (fun y _ => (hb y).2)
  simpa only [mem_Icc,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_comm g.ell] using And.intro hl hu

end Tangential.PhaseBuild
