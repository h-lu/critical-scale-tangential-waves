module
public import Proofs.Neumann.Clip

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def poly (r s t u : Field) : Field := r + s*u + t*(u*u)

namespace Flat
variable {O : Set Pt} {η ζ r s t F b : Field} {n : ℕ} {u : V} {f : M}

structure Law (O : Set Pt) (b F r s t : Field) : Prop where
  free : ContDiffOn ℝ ∞ r (rim O)
  linear : ContDiffOn ℝ ∞ s (rim O)
  quadratic : ContDiffOn ℝ ∞ t (rim O)
  eq : F =ᵐ[μ (side O)] poly r s t b

lemma Law.smooth (h : Law O b F r s t) (hO : IsOpen O) : SmoothLoad O (poly r s t) :=
  polynomial_load hO h.free h.linear h.quadratic

lemma cut_reg (h : Cut O η) (hc : ⇑f =ᵐ[μ D] η) : R f := by
  intro m
  induction m generalizing η f with
  | zero => exact reg_zero _
  | succ i ih =>
    let g := (h.x.mass D).toLp _
    have hg : ⇑g =ᵐ[μ D] dx η := (h.x.mass D).coeFn_toLp
    have hw : W opened (1,0) η (dx η) := ((weak_iff opened).mp (compact_form h.smooth h.compact).1).1
    exact (ih h.x hg).der (der_of_weak ((hw.congr_ae hc.symm).congr_ae_deriv hg.symm))

lemma Law.load (h : Law O b F r s t) (hO : IsOpen O)
    (hη : Cut O η) (hζ : Cut O ζ) (hp : Padded η ζ)
    (he : ⇑(j u) =ᵐ[μ D] ζ*b) (hu : High n u)
    (hf : ⇑f =ᵐ[μ D] η*F) : Reg n f := by
  cases n with
  | zero => exact reg_zero f
  | succ n =>
    obtain ⟨R₀,h₀,e₀⟩ := clip_coeff hO hζ h.free
    obtain ⟨R₁,h₁,e₁⟩ := clip_coeff hO hη h.linear
    obtain ⟨R₂,h₂,e₂⟩ := clip_coeff hO hη h.quadratic
    let g := (hη.mass D).toLp _
    have hg : ⇑g =ᵐ[μ D] η := (hη.mass D).coeFn_toLp
    have heq : f = mult R₀ g + mult R₁ (j u) + mult R₂ (mult (read u) (j u)) := by
      apply Lp.ext
      refine hf.trans (EventuallyEq.trans ?_ ((Lp.coeFn_add ..).trans
        (((Lp.coeFn_add ..).trans ((mult_rep R₀ hg).add (mult_rep R₁ he))).add
          (mult_rep R₂ (mult_rep _ he)))).symm)
      have hh : ∀ᵐ p ∂μ D, p ∈ O → F p = poly r s t b p := by
        rw [← ae_restrict_iff' hO.measurableSet,μ,Measure.restrict_restrict hO.measurableSet,
          inter_comm];exact h.eq
      filter_upwards [ae_restrict_mem opened.measurableSet,hh,hu.read.symm.trans he] with p hd hx hy
      simp only [Pi.add_apply,Pi.mul_apply] at hy ⊢
      rw [e₀ hd,e₁ hd,e₂ hd,hy]
      by_cases hz : p ∈ tsupport η
      · rw [hx (hη.inside hz)]
        simp only [poly,Pi.add_apply,Pi.mul_apply,(hp p hz).self_of_nhds]
        ring
      simp only [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hz]
      ring
    rw [heq]
    exact (((cut_reg hη hg (n+1)).mult (h₀.of_le (by simp))).add
      (hu.mass.mult (h₁.of_le (by simp)))).add (hu.square.mult (h₂.of_le (by simp)))

end Flat

end Tangential.Wall
