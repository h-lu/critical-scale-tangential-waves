module
public import Proofs.Arc.Transverse

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma signed_increment {u v : Line} {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hz : u 0 = 0) (hu : ∀ s, |s| < R → HasDerivAt u (v s) s ∧ a < v s) :
    ∀ r, |r| < R → Real.sign (u r) = Real.sign r ∧ a*|r| ≤ |u r| := by
  have slope (s t : ℝ) (hst : s < t) (hs : -R < s) (ht : t < R) :
      a*(t-s) < u t-u s := by
    have he (x) (hx : x ∈ Icc s t) := hu x
      (abs_lt.mpr ⟨hs.trans_le hx.1,hx.2.trans_lt ht⟩)
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope u v hst
      (fun x hx => (he x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (he x (Ioo_subset_Icc_self hx)).1)
    exact (lt_div_iff₀ (sub_pos.mpr hst)).mp
      ((he _ (Ioo_subset_Icc_self hz)).2.trans_eq h)
  intro r hr
  rcases lt_trichotomy r 0 with hr'|rfl|hr'
  · have he := slope r 0 hr' (abs_lt.mp hr).1 hR
    have hs : u r < 0 := by linarith only [hz,he,mul_neg_of_pos_of_neg ha hr']
    rw [Real.sign_of_neg hr',Real.sign_of_neg hs,abs_of_neg hr',abs_of_neg hs]
    exact ⟨rfl,by linarith only [hz,he]⟩
  · simp [hz]
  have he := slope 0 r hr' (neg_lt_zero.mpr hR) (abs_lt.mp hr).2
  have hs : 0 < u r := by linarith only [hz,he,mul_pos ha hr']
  rw [Real.sign_of_pos hr',Real.sign_of_pos hs,abs_of_pos hr',abs_of_pos hs]
  exact ⟨rfl,by linarith only [hz,he]⟩

variable {g : Geometry}

lemma Frame.band (b : Frame g) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ t r, |r| < R →
      g.tube t r ∈ g.Ω ∧ Real.sign (g.q (g.tube t r)) = Real.sign r ∧
        a*|r| ≤ |g.q (g.tube t r)| ∧ 0 < 1 + g.curvature t*r := by
  obtain ⟨a,R,ha,hR,hb⟩ := b.transverse
  refine ⟨a,R,ha,hR,fun t r hr => ?_⟩
  have hz : g.q (g.tube t 0) = 0 := by rw [tube_zero,b.zero]
  have he := signed_increment (u:=fun r => g.q (g.tube t r))
    (v:=fun r => normalSlope g (t,r)) ha hR hz (fun s hs =>
      ⟨normal_slope b (hb t s hs).1,(hb t s hs).2.1⟩) r hr
  exact ⟨(hb _ _ hr).1,he.1,he.2,(hb _ _ hr).2.2⟩

lemma Frame.radius (b : Frame g) :
    ∃ R : ℝ, 0 < R ∧ ({g with r₀ := R/2} : Geometry).Tubular := by
  obtain ⟨_,s,_,hs,hb⟩ := b.band
  obtain ⟨d,hd,hi⟩ := b.injects
  let R := min s d
  have hR := lt_min hs hd
  refine ⟨R,hR,half_pos hR,R,half_lt_self hR,fun y r hr => ?_,fun x hx => ?_⟩
  · obtain ⟨hm,hq,_,hc⟩ := hb y r (lt_min_iff.mp hr).1
    have hr' := (lt_min_iff.mp hr).2
    exact ⟨hm,b.distance_exact hi y hr',hq,hc,b.unique hi y hr'⟩
  obtain ⟨t,r,he,hx'⟩ := b.represent x
  exact ⟨t,r,hx'.trans_lt hx,he⟩

end Tangential.Arc
