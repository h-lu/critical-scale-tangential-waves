module
public import Proofs.WaveLocal.Cover
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! Identifying the mass representative of the Laplacian for smooth interior fields. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

lemma poisson_lap (hs : IsOpen S) {w : graph S} {e : H S} (hw : Poisson w e)
    (hu : ContDiffOn ℝ ∞ u S) (hi : ⇑(J S w) =ᵐ[μ S] u) :
    ⇑e =ᵐ[μ S] -lap u := by
  have he := (poisson_iff (Wall.represents w) EventuallyEq.rfl).mp hw
  have hb := (Wall.represents w).form.1
  obtain ⟨hx,hy⟩ := coord_smooth hs hu
  have h₁ := (coord_smooth hs hx).1.continuousOn.locallyIntegrableOn (μ:=volume) hs.measurableSet
  have h₂ := (coord_smooth hs hy).2.continuousOn.locallyIntegrableOn (μ:=volume) hs.measurableSet
  have h₃ := Wall.loc (Lp.memLp e)
  have hh : lap u + ⇑e =ᵐ[μ S] (0 : Field) := by
    rw [EventuallyEq,ae_restrict_iff' hs.measurableSet]
    apply hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((h₁.add h₂).add h₃)
    intro φ hφ hc ht
    have ht' := test_lap hs hb he hu hi (φ:=φ) ⟨hφ,hc,ht⟩
    have hr := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₁ hφ.continuous hc ht
    have hs' := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₂ hφ.continuous hc ht
    have hv := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₃ hφ.continuous hc ht
    change (∫ p, φ p • (dx (dx u) p + dy (dy u) p + e p)) = 0
    simp only [smul_add]
    have hj : Integrable (fun p => φ p • dx (dx u) p + φ p • dy (dy u) p) := hr.add hs'
    rw [integral_add hj hv,integral_add hr hs',← eq_neg_iff_add_eq_zero]
    simpa only [smul_eq_mul,mul_comm] using ht'
  filter_upwards [hh] with p hp
  exact (neg_eq_of_add_eq_zero_right hp).symm

lemma laplace_bound (hs : IsOpen S) {e : H S} (hu : ContDiffOn ℝ ∞ u S)
    (hi : ⇑(J S (Wall.inverse S e)) =ᵐ[μ S] u) :
    IntegrableOn (fun p => lap u p ^ 2) S ∧ sqMass S (lap u) ≤ 4*‖e‖^2 := by
  have he := poisson_lap hs (inverse_poisson e) hu hi
  have hb : ⇑(-(e-J S (Wall.inverse S e))) =ᵐ[μ S] lap u :=
    (Lp.coeFn_neg ..).trans (he.neg.trans (EventuallyEq.of_eq (neg_neg _)))
  have hl := (Lp.memLp _).ae_eq hb
  refine ⟨by simp only [sq]; exact hl.integrable_mul hl,?_⟩
  rw [← sq_eq hb,norm_neg]
  have hh := (J_le (Wall.inverse S e)).trans (inverse_bound e)
  have hn := (norm_sub_le e (J S (Wall.inverse S e))).trans (add_le_add le_rfl hh)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]

end Tangential.WaveLocal
