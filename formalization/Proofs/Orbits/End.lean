module
public import Proofs.Orbits.Contact

/-! Two distinct reflection axes give a period. Thus an aperiodic
profile has a strictly monotone Gaussian signal on each end. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Data
open scoped Topology
variable {c : Cells} {W : Field} {a b T : ℝ}

def Aperiodic (W : Field) := ∀ T : ℝ, 0 < T → ¬ Period W T

lemma EvenZ.at_axis (h : EvenZ (shift W a)) (s z : ℝ) : W (s,2*a-z) = W (s,z) := by
  simpa only [shift,sub_add_cancel,show -(z-a)+a = 2*a-z by ring] using h s (z-a)

lemma axes_period (h : EvenZ (shift W a)) (k : EvenZ (shift W b)) :
    Period W (2*(b-a)) := by
  ext x
  rw [shift,show x.2+2*(b-a) = 2*b-(2*a-x.2) by ring,k.at_axis,h.at_axis]

lemma Period.unshift (h : Period (Tangential.shift W a) T) : Period W T := by
  simpa only [← shift_add,neg_add_cancel,shift_zero] using h.shift (-a)

lemma Aperiodic.reverse (h : Aperiodic W) : Aperiodic (rev W) := by
  intro T ht hp
  refine h T ht ?_
  ext x
  have he := congrFun hp (x.1,-(x.2+T))
  simp only [shift,rev,neg_neg,show -(x.2+T)+T = -x.2 by ring] at he
  exact he.symm

lemma Aperiodic.eventually_regular (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    ∃ A : ℝ, ∀ x, A < x → deriv (c.signal W) x ≠ 0 := by
  by_cases he : ∃ a, deriv (c.signal W) a = 0
  · obtain ⟨a,ha⟩ := he
    exact ⟨a,fun x hx h0 => h _ (mul_pos zero_lt_two (sub_pos.mpr hx))
      (axes_period (hc.signal_axis hw ha) (hc.signal_axis hw h0))⟩
  exact ⟨0,fun x _ hx => he ⟨x,hx⟩⟩

lemma Orbit.tail_mono {f : Line} (hf : Continuous f) {A : ℝ}
    (hr : ∀ x, A < x → deriv f x ≠ 0) :
    StrictMonoOn f (Ici A) ∨ StrictAntiOn f (Ici A) := by
  have hne (x y : ℝ) (hx : A ≤ x) (hy : x < y) (he : f x = f y) : False := by
    obtain ⟨z,hz,h0⟩ := exists_deriv_eq_zero hy hf.continuousOn he
    exact hr z (hx.trans_lt hz.1) h0
  have hi : InjOn f (Ici A) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hl|hl|hl
    · exact (hne x y hx hl hxy).elim
    · exact hl
    exact (hne y x hy hl hxy.symm).elim
  have hm (y : ℝ) :=
    (hf.continuousOn (s:=Icc A (max y (A+1)))).strictMonoOn_of_injOn_Icc'
      ((lt_add_one A).le.trans (le_max_right ..)) (hi.mono Icc_subset_Ici_self)
  rcases le_total (f A) (f (A+1)) with h|h
  · left
    intro x hx y hy hxy
    rcases hm y with hu|hu
    · exact hu ⟨hx,hxy.le.trans (le_max_left ..)⟩ ⟨hy,le_max_left ..⟩ hxy
    exact (h.not_gt (hu ⟨le_rfl,(lt_add_one A).le.trans (le_max_right ..)⟩
      ⟨(lt_add_one A).le,le_max_right ..⟩ (lt_add_one _))).elim
  right
  intro x hx y hy hxy
  rcases hm y with hu|hu
  · exact (h.not_gt (hu ⟨le_rfl,(lt_add_one A).le.trans (le_max_right ..)⟩
      ⟨(lt_add_one A).le,le_max_right ..⟩ (lt_add_one _))).elim
  exact hu ⟨hx,hxy.le.trans (le_max_left ..)⟩ ⟨hy,le_max_left ..⟩ hxy

lemma Orbit.tail_limit {f : Line} {A : ℝ} (hb : ∃ B, ∀ z, |f z| ≤ B)
    (hm : StrictMonoOn f (Ici A) ∨ StrictAntiOn f (Ici A)) :
    ∃ m σ : ℝ, Tendsto f atTop (𝓝 m) ∧ |σ| = 1 ∧ ∀ a ≥ A, 0 < σ*(f a-m) := by
  let g := fun t => f (max A t)
  obtain ⟨B,hB⟩ := hb
  have he : g =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop A] with t ht
    simp [g,max_eq_right ht]
  rcases hm with hm|hm
  · have hg : Monotone g := fun x y h =>
      hm.monotoneOn (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)
    have hu : BddAbove (range g) := ⟨B,by rintro _ ⟨z,rfl⟩; exact (abs_le.mp (hB _)).2⟩
    refine ⟨_, -1,(tendsto_atTop_ciSup hg hu).congr' he,by norm_num,fun a ha => ?_⟩
    have hh := hm (show a ∈ Ici A from ha) (show a+1 ∈ Ici A from by exact ha.trans (le_add_of_nonneg_right one_pos.le))
      (lt_add_one _)
    have hl := le_ciSup hu (a+1)
    rw [show g (a+1) = f (a+1) by unfold g; rw [max_eq_right (by linarith)]] at hl
    linarith only [hh,hl]
  have hg : Antitone g := fun x y h =>
    hm.antitoneOn (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)
  have hu : BddBelow (range g) := ⟨-B,by rintro _ ⟨z,rfl⟩; exact (abs_le.mp (hB _)).1⟩
  refine ⟨_,1,(tendsto_atTop_ciInf hg hu).congr' he,abs_one,fun a ha => ?_⟩
  have hh := hm (show a ∈ Ici A from ha) (show a+1 ∈ Ici A from by exact ha.trans (le_add_of_nonneg_right one_pos.le))
    (lt_add_one _)
  have hl := ciInf_le hu (a+1)
  rw [show g (a+1) = f (a+1) by unfold g; rw [max_eq_right (by linarith)]] at hl
  linarith only [hh,hl]

end Tangential
