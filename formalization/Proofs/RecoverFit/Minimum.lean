module
public import Proofs.RecoverFit.Distance

/-! A global least-squares phase gives exact orthogonality and retains the small mass norm. -/
@[expose] public noncomputable section
namespace Tangential.RecoverFit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CylPath WaveTrial WaveParam Wall WaveOps WaveEquation RecoverOrbit 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {B C D K L M R e ε η I₁ I₂ α β μ q m : ℝ} {f u v F G : Field}
  {U V W X Y Z₁ : H g.Ω} {w : Coord g.Ω} {i j : ℕ} {b₀ : Waves}

lemma period (d : Built g c A I₀) (h I : ℝ) (U : H g.Ω) :
    Function.Periodic (objective d h I U) tau := by
  intro δ
  simp only [objective,error,WaveTrial.periodic d h I δ]

lemma minimum (z : Circuit d h 1 I n) (hi : 0 < I) (U : H g.Ω) :
    ∃ δ : ℝ, ⟪direction d h I δ,error d h I U δ⟫ = 0 ∧
      ∀ α, ‖error d h I U δ‖ ≤ ‖error d h I U α‖ := by
  have hg (t : ℝ) := gradient z U t
  have hc : Continuous (objective d h I U) := continuous_iff_continuousAt.mpr
    fun t => (hg t).continuousAt
  have ht : 0 < tau := by unfold tau; positivity
  obtain ⟨δ,_,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hc.continuousOn
  have hm (α : ℝ) : objective d h I U δ ≤ objective d h I U α := by
    obtain ⟨s,hs,h⟩ := (period d h I U).exists_mem_Ico ht α 0
    rw [zero_add] at hs
    rw [h]
    exact he (Ico_subset_Icc_self hs)
  have hv : IsLocalMin (objective d h I U) δ := Eventually.of_forall hm
  have h₀ := (hg δ).deriv.symm.trans hv.deriv_eq_zero
  refine ⟨δ,(mul_eq_zero.mp h₀).resolve_left (neg_ne_zero.mpr (by positivity)),fun α => ?_⟩
  have hs := hm α
  rw [objective,objective,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hs
  exact le_of_sq_le_sq hs (norm_nonneg _)

lemma orthogonal (d : Built g c A I₀) (_hP : 0 < P) :
    AllOrders fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ f, ContinuousOn f g.closed →
      (∃ α, g.Size (f-trial d h I α) (h*e)) →
      ∃ δ, ⟪direction d h I δ,embed d (f-trial d h I δ)⟫ = 0 ∧
        ‖embed d (f-trial d h I δ)‖ ≤ e := by
  obtain ⟨K,hK,hk⟩ := unit_bound d
  intro m hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (inv_pos.mpr hK))]
    with h hh I n z hi f hf he
  obtain ⟨α,ha⟩ := he
  have hp := z.pos
  have hi' := (Real.rpow_pos_of_pos hp P).trans_le hi
  obtain ⟨δ,hd,hb⟩ := minimum z hi' (embed d f)
  have ht (t) : embed d (f-trial d h I t) = error d h I (embed d f) t :=
    embed_sub d hf (test z t).1.continuous.continuousOn
  refine ⟨δ,by rwa [ht],?_⟩
  rw [ht]
  apply (hb α).trans
  rw [← ht]
  refine (hk _ (hf.sub (test z α).1.continuous.continuousOn) _ (by positivity) ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left
    (show h ≤ K⁻¹ from hh) hK.le).trans_eq (mul_inv_cancel₀ hK.ne'))

end Tangential.RecoverFit
