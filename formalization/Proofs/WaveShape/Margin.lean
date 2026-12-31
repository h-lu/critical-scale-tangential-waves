module
public import Proofs.WaveShape.Axis

/-! Uniform separation of the rotated derivative pair and a quantitative central descent. -/
@[expose] public noncomputable section
namespace Tangential.WaveShape
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath CylColumns

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B K L : ℝ} {φ ψ : Profile} {p : WPoint}
  {q : ℝ × ℝ × ℝ} {f : Line} {u : Field}

lemma down (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (y : ℝ) (ha : α ∈ Ioo 0 π) :
    slope d y I α < 0 := by
  rcases hi.1.eq_or_lt with he|hp
  · rw [← he,zero_slope]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2))
      (orientation d y)
  exact falls d ⟨hp,hi.2⟩ y ha

lemma reflect (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (y α : ℝ) :
    slope d y I (-α) = -slope d y I α := by
  rcases hi.1.eq_or_lt with he|hp
  · rw [← he,zero_slope,zero_slope,sin_neg,neg_mul,neg_mul]
  exact odd d ⟨hp,hi.2⟩ y α

lemma nonpos (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (y : ℝ) (ha : α ∈ Icc 0 π) :
    slope d y I α ≤ 0 := by
  rcases ha.1.eq_or_lt with rfl|hl
  · have h := reflect d hi y 0
    rw [neg_zero] at h
    linarith
  rcases ha.2.eq_or_lt with he|hu
  · rw [he]
    have h : slope d y I (-π+tau) = slope d y I (-π) := cycle _ _ _ _
    rw [show -π+tau = π from by unfold tau; ring,reflect d hi] at h
    linarith
  exact (down d hi y ⟨hl,hu⟩).le

def test (d : Built g c A I₀) (p : KPoint) :=
  max (-sin p.2.2 * slope d p.1 p.2.1 p.2.2) (-cos p.2.2 * bend d p.1 p.2.1 p.2.2)

lemma test_pos (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (y : ℝ) (ha : α ∈ Icc (-π) π) : 0 < test d (y,I,α) := by
  rw [test,lt_max_iff]
  rcases lt_trichotomy α 0 with h|rfl|h
  · rcases ha.1.eq_or_lt with he|hl
    · right
      have hv : bend d y I (-π+tau) = bend d y I (-π) := cycle _ _ _ _
      rw [show -π+tau = π from by unfold tau; ring] at hv
      dsimp
      rw [← he,← hv,cos_neg,cos_pi,neg_neg,one_mul]
      rcases hi.1.eq_or_lt with he|hp
      · rw [← he,zero_bend,cos_pi,neg_neg,one_mul]; exact orientation d y
      exact bottom d ⟨hp,hi.2⟩ y
    left
    have hz : -α ∈ Ioo 0 π := ⟨by linarith,by linarith⟩
    have hv := down d hi y hz
    rw [reflect d hi] at hv
    exact mul_pos (by rw [← sin_neg]; exact sin_pos_of_pos_of_lt_pi hz.1 hz.2)
      (neg_lt_zero.mp hv)
  · right
    dsimp
    rw [cos_zero,neg_one_mul,neg_pos]
    rcases hi.1.eq_or_lt with he|hp
    · rw [← he,zero_bend,cos_zero,neg_one_mul]; exact neg_lt_zero.mpr (orientation d y)
    exact top d ⟨hp,hi.2⟩ y
  rcases ha.2.eq_or_lt with he|hu
  · right
    dsimp
    rw [he,cos_pi,neg_neg,one_mul]
    rcases hi.1.eq_or_lt with he|hp
    · rw [← he,zero_bend,cos_pi,neg_neg,one_mul]; exact orientation d y
    exact bottom d ⟨hp,hi.2⟩ y
  exact Or.inl (mul_pos_of_neg_of_neg (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi h hu))
    (down d hi y ⟨h,hu⟩))

lemma compact_bound (d : Built g c A I₀) {F : KPoint → ℝ} (hab : a ≤ b)
    (hc : ∀ q : KPoint, q.2.1 ∈ Icc 0 I₀ → ContinuousAt F q)
    (hp : ∀ y I t, F (y+g.ell,I,t) = F (y,I,t))
    (hz : ∀ y I t, I ∈ Icc 0 I₀ → t ∈ Icc a b → 0 < F (y,I,t)) :
    ∃ e > 0, ∀ y I t, I ∈ Icc 0 I₀ → t ∈ Icc a b → e ≤ F (y,I,t) := by
  let S := Icc 0 g.ell ×ˢ Icc 0 I₀ ×ˢ Icc a b
  have ht : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨p,hq,hm⟩ := ht.exists_isMinOn (f:=F)
    ⟨(0,0,a),left_mem_Icc.mpr d.geo.length.le,left_mem_Icc.mpr d.range.1.le,left_mem_Icc.mpr hab⟩
    (fun q hq => (hc _ hq.2.1).continuousWithinAt)
  refine ⟨F p,hz p.1 p.2.1 p.2.2 hq.2.1 hq.2.2,fun y I t hi ht => ?_⟩
  obtain ⟨u,hu,he⟩ := PhasePath.reduce (f:=fun y => F (y,I,t)) (fun y => hp y I t) d.geo y
  exact (hm (a:=(u,I,t)) ⟨hu,hi,ht⟩).trans_eq he

lemma margin (d : Built g c A I₀) :
    ∃ e > 0, ∀ y I α, I ∈ Icc 0 I₀ →
      e ≤ -sin α * slope d y I α ∨ e ≤ -cos α * bend d y I α := by
  obtain ⟨e,he,hb⟩ := compact_bound d (F:=test d) (show -π ≤ π by linarith [pi_pos])
    (fun q hq => ((continuous_sin.continuousAt.comp (continuous_snd.comp continuous_snd).continuousAt).neg.mul
      (slope_cont d hq)).max
        ((continuous_cos.continuousAt.comp (continuous_snd.comp continuous_snd).continuousAt).neg.mul
          (bend_cont d hq)))
    (fun y I t => by simp only [test,slope,bend,first_per (front_per d),first_per (angle_per (front_per d))])
    (fun y _ _ hi ha => test_pos d hi y ha)
  refine ⟨e,he,fun y I α hi => ?_⟩
  have hp : Function.Periodic (fun t => test d (y,I,t)) tau := by
    intro t
    simp only [test,slope,bend,cycle]
    simp [tau]
  obtain ⟨t,ht,h⟩ := hp.exists_mem_Ico tau_pos α (-π)
  have hw : t ≤ π := by linarith [ht.2,show tau = 2*π from rfl]
  apply le_max_iff.mp
  exact (hb y I t hi ⟨ht.1,hw⟩).trans_eq h.symm

lemma middle (d : Built g c A I₀) :
    ∃ e > 0, ∀ y I t, I ∈ Icc 0 I₀ → t ∈ Icc (π/4) (3*π/4) → e ≤ -slope d y I t :=
  compact_bound d (F:=fun q => -slope d q.1 q.2.1 q.2.2) (by linarith [pi_pos])
    (fun _ hi => (slope_cont d hi).neg)
    (fun y I t => congrArg Neg.neg (first_per (front_per d) y I t))
    (fun y I t hi ht => neg_pos.mpr (down d hi y
      ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩))

end Tangential.WaveShape
