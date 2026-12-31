module
public import Proofs.PeriodicWeak.Test
public import TauCeti.Analysis.Distribution.DuBoisReymond

/-! Primitives and compact mean-zero tests on the arclength cover. -/
@[expose] public noncomputable section
namespace Tangential.PeriodicWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeWeak

variable {T h x : ℝ} {p q f m d l : Line}

def prim (d : Line) (x : ℝ) := ∫ t in (0:ℝ)..x, d t

lemma bounds (hq : HasCompactSupport q) : ∃ a > 0, tsupport q ⊆ Ioo (-a) a := by
  obtain ⟨C,hC⟩ := hq.isCompact.exists_bound_of_continuousOn continuousOn_id
  refine ⟨|C|+1,by positivity,fun y hy => abs_lt.mp ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC _ hy).trans_lt (lt_add_of_le_of_pos (le_abs_self _) one_pos)

lemma antiderivative (hq : compactLine q) (hz : ∫ y, q y = 0) :
    ∃ p, compactLine p ∧ deriv p = q := by
  obtain ⟨a,_,ha⟩ := bounds hq.2
  obtain ⟨p,hp,hs,he⟩ := hq.1.exists_contDiff_deriv_eq_of_integral_eq_zero ha hz
  exact ⟨p,⟨hp,HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self))⟩,he⟩

lemma continuous_prim (hd : LocallyIntegrable d volume) : Continuous (prim d) :=
  intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_iff.mpr
    ((hd.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0

lemma weak_prim (hd : LocallyIntegrable d volume) : LineForm.Weak (prim d) d := by
  refine (LineForm.weak_iff (continuous_prim hd).locallyIntegrable hd).mpr fun φ => ?_
  obtain ⟨a,ha,hs⟩ := bounds φ.2.2
  have hh := TauCeti.hasWeakLineDerivOn_intervalIntegral
    (hd.locallyIntegrableOn (Ioo (-a) a)) (show (0:ℝ) ∈ Ioo (-a) a from ⟨neg_neg_of_pos ha,ha⟩)
  have hm := (TauCeti.hasWeakLineDerivOn_iff hh.locallyIntegrableOn
    hh.locallyIntegrableOn_deriv).mp hh φ.1 φ.2.1 φ.2.2 hs
  simpa only [TauCeti.lineDeriv_one,smul_eq_mul,prim] using hm

lemma by_parts (hd : LocallyIntegrable d volume) (hq : compactLine q) :
    J (prim d) (deriv q) = -J d q :=
  (LineForm.weak_iff (continuous_prim hd).locallyIntegrable hd).mp (weak_prim hd) ⟨q,hq⟩

lemma normalize : ∃ q, compactLine q ∧ ∫ y, q y = 1 := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩
  exact ⟨_,⟨β.contDiff_normed,β.hasCompactSupport_normed⟩,β.integral_normed⟩

end Tangential.PeriodicWeak
