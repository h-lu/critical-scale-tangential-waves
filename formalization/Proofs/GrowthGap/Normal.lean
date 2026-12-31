module
public import Proofs.GrowthGap.Compare

/-! A quantitative normal spectral estimate for the small ground-state projection left by the moving constraint. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap
open LineForm
open scoped RealInnerProductSpace

variable {c : Cells} {b ε z : ℝ} {R f : Field}

lemma unit (hc : c.Lines) : (∫ s, axis c c.φplus s * axis c c.φplus s) = 1 := by
  have hu (z : ℝ) : proj (liftLine c.φplus) (liftLine c.φplus) z = 1 := by
    simpa only [proj,liftLine,← sq] using hc.upper_mode.2.1
  have he := rescaled_unit hc hu 0
  rw [rescale_line] at he
  exact he

lemma normal (hc : c.Lines) (hs : Separated c c.upper c.φplus (c.μ^2) b)
    {u : LineJet} (hu : LineDomain univ u) :
    b*lineMass univ u - (b+1)*(∫ s, axis c c.φplus s*u.1 s)^2 ≤ lineQ univ c.V u := by
  obtain ⟨A,h⟩ := upper_shift hc
  obtain ⟨v,hj,h1,h2⟩ := graph_repr h hu
  obtain ⟨ι,B,κ,w,hb,he,_⟩ := GrowingAxis.basis (NeumannGap.compact h.lower)
  let p := ∫ s, axis c c.φplus s*u.1 s
  have hi := axis_l2 hc hc.upper_mode.1
  let Z : H := hi.toLp _
  have hz : ⇑Z =ᵐ[volume] axis c c.φplus := hi.coeFn_toLp
  have hm : ‖p • Z‖ ^ 2 = p^2 := by
    have hZ := inner_ae hz hz
    rw [real_inner_self_eq_norm_sq,unit hc] at hZ
    rw [norm_smul,mul_pow,hZ,mul_one,Real.norm_eq_abs,sq_abs]
  have hk : ∀ i, b+1 ≤ κ i ∨ ⟪B i,J A v⟫ = ⟪B i,p • Z⟫ := by
    intro i
    refine or_iff_not_imp_left.mpr (fun hn => ?_)
    have hw := (he i).mode (by rw [hb]; exact B.orthonormal.1 _) (V:=scaled c c.upper) (d:=1)
      (fun t => by rw [h.square,Cells.V,scaled,mul_div_assoc])
    obtain ⟨_,r,hr⟩ := hs.2.2 hw.1 (by linarith only [not_le.mp hn])
    rw [← hb,real_inner_smul_right,inner_ae (rep_ae _) hj,inner_ae (rep_ae _) hz,hr]
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,unit hc,mul_one]
    exact mul_comm _ _
  have ht := GrowthGap.compare B hb he (by linarith [hs.1] : 0 ≤ b+1) v _ hk
  rw [hm,h1,h2] at ht
  unfold p at ht
  linarith only [ht]

lemma leakage (hc : c.Lines)
    (hf : MemLp (fun s => f (s,z)) 2) (hr : MemLp (fun s => R (s,z)) 2)
    (ho : proj R f z = 0) (hd : size (R-liftLine (axis c c.φplus)) z ≤ ε) :
    (∫ s, axis c c.φplus s*f (s,z))^2 ≤ ε^2 * size f z ^ 2 := by
  have hi := axis_l2 hc hc.upper_mode.1
  have he : proj (R-liftLine (axis c c.φplus)) f z = -(∫ s, axis c c.φplus s*f (s,z)) := by
    rw [proj_symm,proj]
    simp only [Pi.sub_apply,sub_mul,liftLine]
    erw [integral_sub (hr.integrable_mul hf) (hi.integrable_mul hf)]
    simp only [Pi.mul_apply]
    rw [proj_symm] at ho
    rw [show (∫ s, R (s,z)*f (s,z)) = 0 from ho,zero_sub]
  have hb := proj_bound (f:=R-liftLine (axis c c.φplus)) (g:=f) (hr.sub hi) hf
  rw [he,abs_neg] at hb
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans
    (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))) 2

end Tangential.GrowthGap

