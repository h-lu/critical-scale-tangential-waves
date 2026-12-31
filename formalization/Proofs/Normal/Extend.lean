module
public import Proofs.Normal.Flux

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f g r : M} {e : Pt}

def up : Pt := (0,1)
def below (u : M) : Field := fun p => D.indicator ⇑u (p-up)

lemma below_L (u : M) : L D (below u) :=
  (((memLp_indicator_iff_restrict opened.measurableSet.nullMeasurableSet).mpr
    (Lp.memLp u)).comp_measurePreserving (measurePreserving_sub_right volume up)).restrict D

def Z (u : M) := (below_L u).toLp _
lemma Z_ae (u : M) : ⇑(Z u) =ᵐ[μ D] below u := (below_L u).coeFn_toLp

lemma Z_int (u : M) (ψ : Field) : (∫ p in D, Z u p * ψ p) =
    ∫ p in D, u p * ψ (p+up) := by
  change (∫ p in D, (⇑(Z u) * ψ) p) = _
  rw [integral_congr_ae ((Z_ae u).mul (EventuallyEq.rfl (f:=ψ)))]
  change (∫ p in D, below u p * ψ p) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_),
    ← integral_add_right_eq_self _ up,← integral_indicator opened.measurableSet]
  · simp only [below,add_sub_cancel_right,indicator_mul_left]
  have hh : p-up ∉ D := by
    change ¬0 < p.2 - 1
    change ¬0 < p.2 at hp
    linarith
  rw [below,indicator_of_notMem hh,zero_mul]

lemma compact_form {ψ : Field} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    HOne D (jet ψ) := by
  have hd : ContDiff ℝ 1 ψ := hs.of_le (by simp)
  exact ⟨smooth_weak opened (hs.of_le (by simp)).contDiffOn,
    hs.continuous.memLp_of_hasCompactSupport hc,
    (dx_smooth hs).continuous.memLp_of_hasCompactSupport (Trace.compact_x hd hc),
    (dy_smooth hs).continuous.memLp_of_hasCompactSupport (Trace.compact_y hd hc)⟩

lemma Z_weak (h : ∀ ψ : Field, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ p in D, g p*ψ p) = -(∫ p in D, f p*fderiv ℝ ψ p e)) :
    W opened e (Z f) (Z g) := by
  apply (w_iff opened (loc (Lp.memLp _)) (loc (Lp.memLp _))).mpr
  intro φ ht
  rw [Z_int,Z_int f (fun p => fderiv ℝ φ p e)]
  have hi := h (φ ∘ (fun p => p+up)) (ht.1.comp (contDiff_id.add contDiff_const))
    (ht.2.1.comp_homeomorph (Homeomorph.addRight up))
  have hd (p : Pt) : fderiv ℝ (φ ∘ (fun q => q+up)) p = fderiv ℝ φ (p+up) := by
    rw [fderiv_comp (f:=fun q : Pt => q+up) p (ht.1.differentiable (by simp) _)
      (differentiableAt_id.add_const up),fderiv_add_const (f:=fun q : Pt => q)]
    simp
  simp only [hd,Function.comp_apply] at hi
  exact hi

lemma ZeroFlux.Z (h : ZeroFlux f r) : W opened (0,1) (Flat.Z f) (Flat.Z r) := by
  apply Z_weak
  intro φ hs hc
  obtain ⟨v,hv⟩ := encode (compact_form hs hc)
  have he := h v
  rw [inner_eq EventuallyEq.rfl hv.y,inner_eq EventuallyEq.rfl hv.val] at he
  simp only [← dy_eq (hs.differentiable (by simp) _)]
  exact neg_eq_iff_eq_neg.mp he.symm

lemma Der.Z (h : Der f g) : W opened (1,0) (Flat.Z f) (Flat.Z g) := by
  apply Z_weak
  intro φ hs hc
  obtain ⟨v,hv⟩ := encode (compact_form hs hc)
  have he := h.ibp (der_val v)
  rw [inner_eq EventuallyEq.rfl hv.val,inner_eq EventuallyEq.rfl hv.x] at he
  simp only [← dx_eq (hs.differentiable (by simp) _)]
  exact he

end Tangential.Wall.Flat
