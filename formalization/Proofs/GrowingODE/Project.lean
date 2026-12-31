module
public import Proofs.GrowingODE.Control

/-! The moving-window estimate for normalized projections of weak representatives. -/
@[expose] public noncomputable section
namespace Tangential.GrowingODE
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak

variable {u p : Line} {a t M : ℝ} {f : Field}

def slabAt (t : ℝ) := {x : Pt | |x.2-t| < 1}
def Controlled (f : Field) (w : Line) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t, localN f t ≤ C * exp (w t)
def Slow (u : Line) (w : Line) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t, |u t| + |deriv u t| ≤ C * exp (w t)

lemma slab_prod (t : ℝ) : volume.restrict (slabAt t) =
    (volume : Measure ℝ).prod (volume.restrict (Ioo (t-1) (t+1))) := by
  have he : slabAt t = (univ : Set ℝ) ×ˢ Ioo (t-1) (t+1) := by
    ext p
    simp only [slabAt,mem_ofPred_eq,abs_lt,mem_prod,mem_univ,true_and,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he]
  change (volume.prod volume).restrict _ = _
  rw [← Measure.prod_restrict,Measure.restrict_univ]

lemma projected (hf : OnStrips f) (hp : MemLp p 2)
    (hn : (∫ s, p s * p s) = 1) (he : moment f p =ᵐ[volume] u) (t : ℝ) :
    cost u t ≤ localN f t ^ 2 := by
  have hs : slabAt t ⊆ band (|t|+1) := by
    intro x hx
    change |x.2| < _
    have hh : |x.2-t| < 1 := hx
    linarith only [hh,abs_sub_abs_le_abs_sub x.2 t]
  have hv := (hf _ (by positivity : 0 < |t|+1)).mono_measure (Measure.restrict_mono hs le_rfl)
  rw [slab_prod] at hv
  have hh := (moment_bound hv hp hn).2
  rw [cost,window,integral_Icc_eq_integral_Ioo,localN,l2Norm]
  erw [Real.sq_sqrt (show 0 ≤ sqMass (slabAt t) f from integral_nonneg fun x => sq_nonneg _)]
  unfold sqMass
  change _ ≤ ∫ x in slabAt t, f x^2
  rw [slab_prod]
  exact le_trans (le_of_eq (integral_congr_ae
    (ae_restrict_of_ae (he.mono fun z hz => congrArg (·^2) hz.symm)))) hh

lemma slow {w : Line} (hf : OnStrips f) (hp : MemLp p 2) (hn : (∫ s, p s*p s) = 1)
    (he : moment f p =ᵐ[volume] u) (hu : Scalar a u) (h : Controlled f w) : Slow u w := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(10+4*|a|)*C,by positivity,fun z => ?_⟩
  rw [mul_assoc]
  exact pointwise hu (by positivity) ((projected hf hp hn he _).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h z) _))

end Tangential.GrowingODE

