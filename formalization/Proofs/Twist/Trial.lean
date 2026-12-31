module
public import Proofs.Twist.Wind

/-! Identification of the extended jets on the fundamental domain
and the real and imaginary energy pairings of complex combinations. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Floquet Set Filter MeasureTheory Repeat Nodal
open scoped Topology
variable {T β : ℝ} {f U : Field} {u v w y : Jet} {i : ℕ}

def agree (T : ℝ) (u v : Jet) :=
  ∀ p ∈ slab T, u.1 p = v.1 p ∧ u.2.1 p = v.2.1 p ∧ u.2.2 p = v.2.2 p

lemma agree.confined (h : agree T u v) (hv : Confined (slab T) v) : Confined (slab T) u := by
  have hm := ae_restrict_mem (μ:=volume) (region_meas (some T))
  refine ⟨⟨hv.1.1.ae_eq ?_,hv.1.2.1.ae_eq ?_,hv.1.2.2.ae_eq ?_⟩,Integrable.congr hv.2 ?_⟩
  · exact hm.mono fun p hp => (h p hp).1.symm
  · exact hm.mono fun p hp => (h p hp).2.1.symm
  · exact hm.mono fun p hp => (h p hp).2.2.symm
  exact hm.mono fun p hp => by simp only [(h p hp).1]

lemma agree.energy_eq (h : agree T u v) (g : agree T w y) :
    energy (some T) U u w = energy (some T) U v y := by
  refine setIntegral_congr_fun (region_meas (some T)) fun p hp => ?_
  simp only [cross,(h p hp).1,(h p hp).2.1,(h p hp).2.2,(g p hp).1,(g p hp).2.1,(g p hp).2.2]

lemma wind_re (ht : 0 < T) (u : Jet) (z : ℂ) :
    agree T (reJet (z • windJet T β u)) (z.re • u) := by
  intro p hp
  simp [reJet,splitJet,windJet,wind_base ht _ _ hp]
lemma wind_im (ht : 0 < T) (u : Jet) (z : ℂ) :
    agree T (imJet (z • windJet T β u)) (z.im • u) := by
  intro p hp
  simp [imJet,splitJet,windJet,wind_base ht _ _ hp]

lemma wind_domain (hi : i < 2) (hs : Side (arc T (T/2) i) f)
    (hv : CellForm (some T) (part (arc T (T/2) i) f)) :
    TwistDomain T β (windJet T β (part (arc T (T/2) i) f)) := by
  let u := part (arc T (T/2) i) f
  obtain ⟨ht,hp,hx,hy⟩ := hv.2.2
  refine ⟨ht,wind_period ht hp,wind_period ht hx,wind_period ht hy,
    wind_weak ht hi hs _ (fun z r => by simp),
    wind_weak ht hi hs _ (fun z r => by simp),?_,?_⟩
  · simpa only [one_smul,Complex.one_re] using
      (wind_re (β:=β) ht u 1).confined (hv.2.1.smul (1:ℂ).re)
  simpa only [one_smul] using (wind_im (β:=β) ht u 1).confined (hv.2.1.smul (1:ℂ).im)

lemma wind_orthogonal (hu : Matched U) (hv : TwistDomain T β (windJet T β v))
    (hw : TwistDomain T β (windJet T β w)) (he : energy (some T) U v w = 0) (a b : ℂ) :
    E T U (a • windJet T β v) (b • windJet T β w) = 0 := by
  have hh (x y : ℝ) : energy (some T) U (x • v) (y • w) = 0 := by
    rw [energy_smul,energy_comm,energy_smul,energy_comm,he,mul_zero,mul_zero]
  rw [E_eq hu (hv.smul a) (hw.smul b),
    (wind_re hv.1 v a).energy_eq (wind_re hw.1 w b),
    (wind_im hv.1 v a).energy_eq (wind_im hw.1 w b),hh,hh,add_zero]

lemma wind_cont (ht : 0 < T) (hi : i < 2) (hs : Side (arc T (T/2) i) f) :
    Continuous (wind T β ((arc T (T/2) i).indicator f)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨S,k,hp,hk⟩ := wind_constant ht hi p
  have hc := continuous_const (y:=multiplier β ^ k) |>.mul
    (Complex.continuous_ofReal.comp hs.continuous)
  refine hc.continuousAt.congr ?_
  filter_upwards [S.isOpen.mem_nhds hp] with y hy
  by_cases h : y ∈ arc T (T/2) i
  · simp only [wind,hk y hy h,Pi.mul_apply,Function.comp_apply]
  simp [wind,h]

end Tangential.Twist
