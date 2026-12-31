module
public import Proofs.Transfer.Identity
public import Proofs.Transfer.Rotate

/-! A single plane comparison function bounds the mass on long cylinders. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter Galerkin
open scoped ContDiff
variable {T R : ℝ} {f W : Field} {v : Jet} {c : Cells}

lemma Wrap.cut (p : Line) (hp : compactLine p) (v : Jet) :
    ∃ R, 0 ≤ R ∧ compact R (cutJet p v) := by
  obtain ⟨C,hC⟩ := hp.2.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hp.2.deriv.isBounded.exists_norm_le
  let R := max 0 (max C D)
  have hh (x : Pt) (hx : R < |x.2|) : vanishesAt (cutJet p v) x := by
    have hz : p x.2 = 0 := by
      by_contra hi
      exact hx.not_ge ((hC _ (subset_tsupport _ hi)).trans ((le_max_left ..).trans (le_max_right ..)))
    have hg : deriv p x.2 = 0 := by
      by_contra hi
      exact hx.not_ge ((hD _ (subset_tsupport _ hi)).trans ((le_max_right ..).trans (le_max_right ..)))
    simp [vanishesAt,cutJet,transverse,hz,hg]
  exact ⟨R,le_max_left ..,fun x h => (hh x h).1,fun x h => (hh x h).2.1,fun x h => (hh x h).2.2⟩

lemma Wrap.tensor_trial : ∃ (v : Jet) (R : ℝ), 0 ≤ R ∧ compact R v ∧ CellForm none v ∧
    L2Cell none (v.1*v.1) ∧ 0 < pair none (v.1*v.1) v.1 := by
  let p : Line := fun z => patch 1 z * patch 1 z
  have hp : compactLine p :=
    ⟨(patch_reg 1).mul (patch_reg 1),(patch_compact one_pos).mul_left⟩
  have hp0 : p 0 = 1 := by
    unfold p patch
    rw [ramp_right one_pos (by norm_num : (3:ℝ)*1/4 ≤ 0+1),ramp_left one_pos (by norm_num)]
    norm_num
  let f := tensor p p
  have hf := tensor_test hp hp
  have hc : Continuous f := hf.1.continuous
  have hs : HasCompactSupport f := hf.2.1
  have hw : Continuous normalWeight := by unfold normalWeight; fun_prop
  have hv : CellForm none (jet f) := by
    refine jet_form (hf.1.of_le (by simp)) trivial (confined_iff.mpr ⟨⟨?_,?_,?_⟩,?_⟩)
    · exact hc.memLp_of_hasCompactSupport hs
    · rw [jet,show dx f = _ from dx_tensor p p]
      exact (tensor_test hp.der hp).1.continuous.memLp_of_hasCompactSupport (tensor_test hp.der hp).2.1
    · rw [jet,show dy f = _ from dy_tensor p p]
      exact (tensor_test hp hp.der).1.continuous.memLp_of_hasCompactSupport (tensor_test hp hp.der).2.1
    exact (hw.mul hc).memLp_of_hasCompactSupport hs.mul_left
  have hi : L2Cell none (f*f) := (hc.mul hc).memLp_of_hasCompactSupport hs.mul_left
  have he : 0 < pair none (f*f) f := by
    rw [pair,region,Measure.restrict_univ]
    apply integral_pos_of_integrable_nonneg_ne_zero ((hc.mul hc).mul hc)
      (x := (0,0)) _ (fun x => ?_)
    · simp [f,tensor,hp0]
    · exact ((hc.mul hc).mul hc).integrable_of_hasCompactSupport hs.mul_left
    have hfx : 0 ≤ f x := mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_nonneg (mul_self_nonneg _) hfx
  obtain ⟨C,hC⟩ := hp.2.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hp.2.deriv.isBounded.exists_norm_le
  let R := max 0 (max C D)
  have hh (x : Pt) (hx : R < |x.2|) : vanishesAt (jet f) x := by
    have hz : p x.2 = 0 := by
      by_contra h
      exact hx.not_ge ((hC _ (subset_tsupport _ h)).trans ((le_max_left ..).trans (le_max_right ..)))
    have hg : deriv p x.2 = 0 := by
      by_contra h
      exact hx.not_ge ((hD _ (subset_tsupport _ h)).trans ((le_max_right ..).trans (le_max_right ..)))
    simp only [vanishesAt,jet,f,dx_tensor,dy_tensor,tensor,hz,hg,mul_zero,and_self]
  exact ⟨_,R,le_max_left ..,
    ⟨fun x h => (hh x h).1,fun x h => (hh x h).2.1,fun x h => (hh x h).2.2⟩,hv,hi,he⟩

lemma Variational.plane_comparison (h : Variational c.upper T W) (hc : c.Lines)
    (hv : CellForm none v) (hl : L2Cell none (v.1*v.1)) (h0 : 0 ≤ R)
    (hs : Wrap.compact R v) (hR : 2*R < T) :
    cubic T W * pair none (v.1*v.1) v.1 ^ 2 ≤ cellQ none (liftLine c.upper) v ^ 3 := by
  have ht := h.allowed.1
  have hf := Wrap.form ht hR h0 hs hv
  have hm := (locallyIntegrableOn_univ.mp hf.1.1).aestronglyMeasurable
  have he := h.comparison _ hf (Wrap.l2 ht hl (hm.mul hm))
  rw [Wrap.q ht hR hs hv hc.1.lift rfl] at he
  have hz : Wrap.supported R ((v.1*v.1)*v.1) := fun x hx => by simp [hs.1 x hx]
  have hi := Wrap.integral ht hR hz (hl.integrable_mul hv.l2)
  change cubic T (Wrap.fold ht v).1 = pair none (v.1*v.1) v.1 at hi
  rwa [hi] at he

lemma Cells.Lines.long_bound (hc : c.Lines) :
    ∃ R M : ℝ, ∀ T : ℝ, R < T → ∀ W, Variational c.upper T W →
      cubic T W ≤ M ∧ (∫ x in slab T, W x ^ 2) ≤ M := by
  obtain ⟨v,r,h0,hs,hv,hl,hp⟩ := Wrap.tensor_trial
  refine ⟨2*r,cellQ none (liftLine c.upper) v ^ 3 / pair none (v.1*v.1) v.1 ^ 2,
    fun T ht W h => ?_⟩
  have he := (le_div_iff₀ (pow_pos hp 2)).mpr (h.plane_comparison hc hv hl h0 hs ht)
  exact ⟨he,(h.mass_le hc).trans he⟩

end Tangential

