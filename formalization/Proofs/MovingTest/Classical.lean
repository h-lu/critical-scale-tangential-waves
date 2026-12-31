module
public import Proofs.MovingTest.Second

/-! Simultaneous continuous representatives and the classical equations for the moving moments. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R V : Field} {p q r : Line} {η : ℝ} {u : Jet}

open Classical in
def continuousRep (p : Line) : Line :=
  if h : ∃ g, p =ᵐ[volume] g ∧ Continuous g then h.choose else 0

lemma continuousRep_spec (h : LineForm.Weak p q) (hq : LocallyIntegrable q volume) :
    p =ᵐ[volume] continuousRep p ∧ Continuous (continuousRep p) := by
  obtain ⟨d,hd⟩ := h.exists_ae_eq_add_intervalIntegral_top 0
  have hh : ∃ g, p =ᵐ[volume] g ∧ Continuous g :=
    ⟨_,hd,continuous_const.add (intervalIntegral.continuous_primitive
      (fun x y => intervalIntegrable_iff.mpr
        ((hq.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0)⟩
  rw [continuousRep,dite_eq_left hh]
  exact hh.choose_spec

lemma rep_deriv (h : LineForm.Weak p q) (hp : Continuous p)
    (he : q =ᵐ[volume] r) (hr : Continuous r) :
    Differentiable ℝ p ∧ deriv p = r := by
  obtain ⟨g,hg,hd⟩ := LineForm.classical_of_weak (h.congr_ae_deriv (ae_restrict_of_ae he)) hr
  have hh : Differentiable ℝ g := fun t => (hd t).differentiableAt
  rw [(hp.ae_eq_iff_eq volume hh.continuous).mp hg]
  exact ⟨hh,funext fun t => (hd t).deriv⟩

def coordM (u : Jet) (f : Field) := continuousRep (proj f u.1)
def coordD (u : Jet) (f : Field) := continuousRep (speed f u)
def coordE (V R : Field) (u : Jet) : Line := fun z =>
  2 * coordM u R z * proj R (op V R) z - coordM u (op V R) z - 2 * coordD u (dy R) z

def coordA (V R : Field) (η : ℝ) (u : Jet) (f : Field) : Line :=
  coordM u (op V f) + (2:ℝ) • coordD u (dy f) -
    correction V R η (coordM u R) (coordD u R) (coordE V R u) f

namespace Reduced

lemma M (h : Reduced V R η u) (hf : Good f) :
    proj f u.1 =ᵐ[volume] coordM u f ∧ Continuous (coordM u f) :=
  continuousRep_spec (weak_proj h.form hf) (speed_loc h.form hf)

lemma D (h : Reduced V R η u) (hf : Good f) :
    speed f u =ᵐ[volume] coordD u f ∧ Continuous (coordD u f) :=
  continuousRep_spec (h.second hf).2 (h.second hf).1

lemma E (h : Reduced V R η u) :
    extra V R u =ᵐ[volume] coordE V R u ∧ Continuous (coordE V R u) := by
  have ha := h.M h.axis
  have hb := h.M (h.axis.operator h.potential)
  have hc := h.D h.axis.y
  constructor
  · filter_upwards [ha.1,hb.1,hc.1] with z h1 h2 h3
    rw [extra,coordE,h1,h2,h3]
  exact (((continuous_const.mul ha.2).mul (h.axis.projected
    (h.axis.operator h.potential)).continuous).sub hb.2).sub (continuous_const.mul hc.2)

lemma first (h : Reduced V R η u) (hf : Good f) :
    Differentiable ℝ (coordM u f) ∧ deriv (coordM u f) = coordD u f :=
  rep_deriv ((weak_proj h.form hf).congr_ae (ae_restrict_of_ae (h.M hf).1)) (h.M hf).2
    (h.D hf).1 (h.D hf).2

lemma next (h : Reduced V R η u) (hf : Good f) :
    Differentiable ℝ (coordD u f) ∧ deriv (coordD u f) = coordA V R η u f := by
  refine rep_deriv ((h.second hf).2.congr_ae (ae_restrict_of_ae (h.D hf).1)) (h.D hf).2 ?_ ?_
  · filter_upwards [(h.M (hf.operator h.potential)).1,(h.D hf.y).1,(h.M h.axis).1,
      (h.D h.axis).1,h.E.1] with z ha hb hc hd he
    simp only [accel,coordA,correction,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,
      ha,hb,hc,hd,he]
  exact (((h.M (hf.operator h.potential)).2.add ((h.D hf.y).2.const_smul (2:ℝ))).sub
    (((((h.M h.axis).2.mul ((h.axis.operator h.potential).projected hf).continuous).sub
      (((h.D h.axis).2.mul (h.axis.y.projected hf).continuous).const_smul (2:ℝ))).sub
      (h.E.2.mul (h.axis.projected hf).continuous)).const_smul (1-η)))

end Reduced

end Tangential.MovingTest

