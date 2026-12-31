module
public import Proofs.Transverse.Work

/-! Classification once the transverse component vanishes. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

variable {V R U F : Field} {η : ℝ} {u : Jet}

lemma coord_eq (h : Reduced V R η u) (k : Realizes V R η u F) (he : off R F = 0)
    (f : Field) (hf : Good f) (z : ℝ) :
    coordM u f z = coordM u R z * proj R f z := by
  have hh := proj_off ((k.sections h).2 z) h.axis hf
  rw [he,proj_symm f R,k.projected h hf,k.projected h h.axis,
    show proj f 0 z = 0 by simp [proj]] at hh
  exact sub_eq_zero.mp hh.symm

lemma coord_momentum (h : Reduced V R η u) (k : Realizes V R η u F) (he : off R F = 0) :
    momentum R η u = coordD u R := by
  ext z
  have hh := off_first h k z
  rw [he,show proj (dy R) 0 z = 0 by simp [proj]] at hh
  rw [momentum,← hh,mul_zero,sub_zero]

lemma dependent {p q P : Line} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hc : Continuous P) (hs : p 0 = 0 → deriv p 0 ≠ 0)
    (h1 : ∀ t, deriv (deriv p) t = p t * P t)
    (h2 : ∀ t, deriv (deriv q) t = q t * P t)
    (he : p 0 * deriv q 0 - deriv p 0 * q 0 = 0) :
    ∃ b : ℝ, ∀ z, q z = b * p z := by
  obtain ⟨b,hb,hd⟩ : ∃ b : ℝ, q 0 = b*p 0 ∧ deriv q 0 = b*deriv p 0 := by
    by_cases hz : p 0 = 0
    · rw [hz,zero_mul,zero_sub,neg_eq_zero] at he
      exact ⟨deriv q 0/deriv p 0,by rw [(mul_eq_zero.mp he).resolve_left (hs hz),hz,mul_zero],
        (div_mul_cancel₀ _ (hs hz)).symm⟩
    refine ⟨q 0 / p 0,(div_mul_cancel₀ _ hz).symm,?_⟩
    field_simp
    linarith only [he]
  have hq' : ContDiff ℝ ∞ (deriv q) := hq.deriv'
  have hp' : ContDiff ℝ ∞ (deriv p) := hp.deriv'
  have hh := linear_Cauchy (f:=fun t => q t - b*p t)
    (g:=fun t => deriv q t - b*deriv p t) hc
    (fun t => ((hq.differentiable (by simp) t).hasDerivAt.sub
      ((hp.differentiable (by simp) t).hasDerivAt.const_mul b)))
    (fun t => by
      have hh := (hq'.differentiable (by simp) t).hasDerivAt.sub
        ((hp'.differentiable (by simp) t).hasDerivAt.const_mul b)
      rw [h1,h2] at hh
      convert hh using 1
      ring)
    (sub_eq_zero.mpr hb) (sub_eq_zero.mpr hd)
  exact ⟨b,fun z => sub_eq_zero.mp (congrFun hh z)⟩

theorem proportional (h : Reduced V R η u) (k : Realizes V R η u F)
    (a : Translation V R U) (hz : bracket R U η u = 0) (he : off R F = 0) :
    ∃ b : ℝ, F = b • U := by
  have hh : ∀ t, deriv (deriv (coordM u R)) t = coordM u R t * proj R (op V R) t := by
    intro t
    rw [(h.first h.axis).2,← coord_momentum h k he,(momentum_deriv h t).deriv,
      coord_eq h k he _ (h.axis.operator h.potential)]
    ring
  have hb : proj R U 0 * deriv (coordM u R) 0 - deriv (proj R U) 0 * coordM u R 0 = 0 := by
    rw [(h.first h.axis).2,← coord_momentum h k he]
    exact congrFun hz 0
  obtain ⟨b,hb⟩ := dependent a.signed (h.smooth h.axis).1
    (h.axis.projected (h.axis.operator h.potential)).continuous a.simple a.scalar hh hb
  rw [off,sub_eq_zero,k.projected h h.axis] at he
  refine ⟨b,?_⟩
  ext x
  rw [he,Pi.smul_apply,smul_eq_mul,a.aligned x,Pi.mul_apply,transverse,hb,mul_assoc]

end Tangential.Transverse

