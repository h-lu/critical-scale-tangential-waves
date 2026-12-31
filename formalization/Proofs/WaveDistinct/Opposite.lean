module
public import Proofs.WaveDistinct.Injective

/-! Opposite critical phases, including the case of constant reduced energy. -/
@[expose] public noncomputable section
namespace Tangential.WaveDistinct
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma same_value (hf : Function.Periodic f tau) (h : SameAngle tau α β) :
    f α = f β := by
  obtain ⟨k,hk⟩ := h
  rw [show α = β + k • tau by rw [zsmul_eq_mul]; linarith,hf.zsmul k]

lemma extremes (hf : Continuous f) (hp : Function.Periodic f tau) :
    ∃ a b, IsLocalMin f a ∧ IsLocalMax f b ∧ ¬ SameAngle tau a b := by
  have hn := nonempty_Icc.mpr tau_pos.le
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn hn hf.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn hn hf.continuousOn
  have he (t : ℝ) : f a ≤ f t ∧ f t ≤ f b := by
    obtain ⟨s,hs,h⟩ := hp.exists_mem_Ico tau_pos t 0
    rw [zero_add] at hs
    rw [h]
    exact ⟨ha (Ico_subset_Icc_self hs),hb (Ico_subset_Icc_self hs)⟩
  by_cases h : SameAngle tau a b
  · have hv := same_value hp h
    have hk (s t : ℝ) : f s ≤ f t := (he s).2.trans (hv.ge.trans (he t).1)
    refine ⟨0,π,Eventually.of_forall (hk _),Eventually.of_forall (fun t => hk t _),?_⟩
    intro hu
    have hh := same_value (f:=cos) cos_periodic hu
    norm_num at hh
  exact ⟨a,b,Eventually.of_forall (fun t => (he t).1),Eventually.of_forall (fun t => (he t).2),h⟩

lemma from_sign (hh : Real.sign a = Real.sign b) : (0 ≤ b → 0 ≤ a) ∧ (b ≤ 0 → a ≤ 0) := by
  constructor
  · intro hb
    by_contra! ha
    rw [Real.sign_of_neg ha] at hh
    rcases hb.eq_or_lt with h|h
    · rw [← h,Real.sign_zero] at hh; norm_num at hh
    rw [Real.sign_of_pos h] at hh
    norm_num at hh
  intro hb
  by_contra! ha
  rw [Real.sign_of_pos ha] at hh
  rcases hb.eq_or_lt with h|h
  · rw [h,Real.sign_zero] at hh; norm_num at hh
  rw [Real.sign_of_neg h] at hh
  norm_num at hh

lemma opposite (z : Data d h I n)
    (hi : ∀ α β, g.equal (WaveLevel.actual d h I α) (WaveLevel.actual d h I β) ↔ SameAngle tau α β)
    (hs : ∀ δ, (waves d).Critical g A h n I δ → g.Solution h ((waves d).u A h n I δ))
    (hw : ∀ δ, (waves d).Critical g A h n I δ → (waves d).PhaseWindow g A a h n I δ) :
    (waves d).OppositePhases g A h n I := by
  have he := (WaveEnergy.smooth z).continuous
  obtain ⟨α,β,hα,hβ,hn⟩ := extremes he (WaveEnergy.periodic z)
  have ha := hα.deriv_eq_zero
  have hb := hβ.deriv_eq_zero
  have hg (δ : ℝ) (hc : (waves d).Critical g A h n I δ) :
      Real.sign ((waves d).phaseLevel g A h n I δ) =
        Real.sign (deriv (deriv ((waves d).energy g A h n I)) δ) := by
    have hh := (hw δ hc).2.2.2.2.2.2.1
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hh
    exact hh
  exact ⟨α,β,ha,hb,hs α ha,hs β hb,fun h => hn ((hi α β).mp h),
    (from_sign (hg α ha)).1 (OAI.DeGiorgi.second_deriv_nonneg_of_local_min he.continuousAt hα),
    (from_sign (hg β hb)).2 (d2_nonpos he.continuousAt hβ)⟩

end Tangential.WaveDistinct
