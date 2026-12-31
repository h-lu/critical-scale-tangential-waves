module
public import Proofs.WaveDistinct.Velocity

/-! Phase identification on the circle by an actual point of the interface. -/
@[expose] public noncomputable section
namespace Tangential.WaveDistinct
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma strict (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ a b : ℝ, a < b → b-a ≤ π → ∃ t, sample d h I t b < sample d h I t a := by
  obtain ⟨μ,hμ,hm⟩ := middle d
  filter_upwards [velocity d hP (show 0 < μ/4 by positivity)] with h hv I n z hi a b ha hb
  obtain ⟨t,ht⟩ := hit z 0 (π/2-(a+b)/2)
  have he (u : ℝ) : phase d h 1 I u t = π/2-(a+b)/2+u := by
    rw [← ht]; simp [phase]
  have hl := (Real.rpow_pos_of_pos z.pos P).trans_le hi
  have hr := Real.sqrt_pos.mpr (mul_pos two_pos hl)
  obtain ⟨hd,hk⟩ := hv I n z hi t
  refine ⟨t,descent hd ha (mul_pos (show 0 < μ/4 by positivity) hr) ?_ ?_⟩
  · intro s hs
    have hs' := WaveShape.nonpos d z.act (h*t) (α:=phase d h 1 I s t)
      ⟨by rw [he]; linarith [hs.1],by rw [he]; linarith [hs.2]⟩
    linarith only [(abs_le.mp (hk s)).2,mul_nonpos_of_nonneg_of_nonpos hr.le hs']
  intro s hs
  have hs' := hm (h*t) I (phase d h 1 I s t) z.act
    ⟨by rw [he]; linarith [hs.1],by rw [he]; linarith [hs.2]⟩
  linarith only [(abs_le.mp (hk s)).2,mul_le_mul_of_nonneg_left hs' hr.le]

lemma same (z : Circuit d h 1 I n) (hi : 0 < I) (he : SameAngle tau α β) :
    corrected d h I α = corrected d h I β := by
  obtain ⟨k,hk⟩ := he
  have hα : α = β + k • tau := by rw [zsmul_eq_mul]; linarith
  rw [hα,(corrected_period z hi).zsmul k]

lemma recover_equal (hh : 0 < h) (he : g.equal (Geometry.recover A h u) (Geometry.recover A h v)) :
    g.equal u v := by
  intro x hx
  have hv := he hx
  simp only [Geometry.recover,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_right_inj,mul_right_inj' hh.ne'] at hv
  exact hv

theorem injective (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ α β, g.equal (WaveLevel.actual d h I α) (WaveLevel.actual d h I β) ↔ SameAngle tau α β := by
  filter_upwards [strict d hP] with h hs I n z hi α β
  have hp := (Real.rpow_pos_of_pos z.pos P).trans_le hi
  constructor
  · intro he
    have hv := recover_equal z.pos he
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico tau_pos α (β-π)
    let a := α - k • tau
    have hu : ∀ t, sample d h I t a = sample d h I t β := by
      intro t
      rw [sample,sample,show a = _ from rfl,(corrected_period z hp).sub_zsmul_eq]
      exact hv (subset_closure (d.geo.mem _))
    have ha : a ∈ Ico (β-π) (β-π+tau) := hk
    rcases lt_trichotomy a β with hl|hl|hl
    · obtain ⟨t,ht⟩ := hs I n z hi a β hl (by linarith [ha.1])
      exact (ht.ne (hu t).symm).elim
    · exact ⟨k,by rw [← zsmul_eq_mul]; unfold a at hl; linarith⟩
    obtain ⟨t,ht⟩ := hs I n z hi β a hl (by linarith [ha.2,show tau = 2*π from rfl])
    exact (ht.ne (hu t)).elim
  intro he
  rw [WaveLevel.actual,WaveLevel.actual,same z hp he]
  exact fun _ _ => rfl

end Tangential.WaveDistinct
