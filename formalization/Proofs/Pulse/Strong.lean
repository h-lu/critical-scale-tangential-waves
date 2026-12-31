module
public import Proofs.Pulse.Translation

/-! Local propagation of zeros on connected open subsets of the plane.
This form of the strong minimum principle works on a reflection half-plane. -/
public noncomputable section
namespace Tangential
open Set Filter Metric
open scoped Topology ContDiff
variable {f V : Field} {S : Set Pt} {z : Pt}

lemma dist_sq_le_rad (x y : Pt) : dist x y ^ 2 ≤ rad2 y x := by
  rw [dist_eq_norm_sub,← show mag (x-y)^2 = rad2 y x by rw [mag_sq]; rfl]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_mag _) _

lemma zero_near (hf : ContDiff ℝ 2 f) (hV : Continuous V) (hs : IsOpen S)
    (hn : ∀ x ∈ S, 0 ≤ f x) (he : ∀ x ∈ S, lap f x ≤ V x*f x) (hz : z ∈ S)
    (h0 : f z = 0) : z ∈ interior {x | f x = 0} := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  have ht : Continuous (fun y => rad2 y z) := by unfold rad2; fun_prop
  have hlt : rad2 z z < (r/2)^2 := by rw [rad2_self]; positivity
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
  change rad2 y z < (r/2)^2 at hy
  have hball (x : Pt) (hx : rad2 y x ≤ rad2 y z) : x ∈ S := by
    apply hr'
    rw [mem_ball]
    have h1 := (dist_sq_le_rad x y).trans_lt (hx.trans_lt hy)
    have h2 := (dist_sq_le_rad z y).trans_lt hy
    rw [dist_comm z] at h2
    have hx' : dist x y < r/2 := by nlinarith
    have hy' : dist y z < r/2 := by nlinarith
    linarith [dist_triangle x y z]
  change f y = 0
  by_contra hne
  let K := {x | f x = 0} ∩ {x | rad2 y x ≤ rad2 y z}
  have hc : IsCompact K :=
    (compact_rad2 y _).inter_left (isClosed_eq hf.continuous continuous_const)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨z,h0,show rad2 y z ≤ rad2 y z from le_rfl⟩
    (smooth_rad2 y).continuous.continuousOn
  have hp0 : f p = 0 := hp.1
  have hpy : p ≠ y := by rintro rfl; contradiction
  have hn' (x) (hx : rad2 y x ≤ rad2 y p) := hn x (hball x (hx.trans hp.2))
  have hpos (x) (hx : rad2 y x < rad2 y p) : 0 < f x :=
    (hn' x hx.le).lt_of_ne fun h => hx.not_ge (hm ⟨h.symm,hx.le.trans hp.2⟩)
  obtain ⟨q,_,hq⟩ := (compact_rad2 y (rad2 y p)).exists_isMaxOn
    ⟨p,show rad2 y p ≤ rad2 y p from le_rfl⟩ hV.continuousOn
  have hu (x) (hx : rad2 y x < rad2 y p) : lap f x ≤ max 1 (V q)*f x :=
    (he _ (hball x (hx.le.trans hp.2))).trans (mul_le_mul_of_nonneg_right
      ((hq hx.le).trans (le_max_right _ _)) (hn' _ hx.le))
  have hh := hopf (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hf hp0 hpy hn' hpos hu
  have hmin : IsLocalMin f p := by
    filter_upwards [hs.mem_nhds (hball _ hp.2)] with x hx
    exact hp0.le.trans (hn x hx)
  rw [hmin.fderiv_eq_zero] at hh
  exact lt_irrefl (0 : ℝ) hh

theorem strong_on (hf : ContDiff ℝ 2 f) (hV : Continuous V) (hs : IsOpen S)
    (hc : IsPreconnected S) (hn : ∀ x ∈ S, 0 ≤ f x)
    (he : ∀ x ∈ S, lap f x ≤ V x*f x) :
    (∀ x ∈ S, f x = 0) ∨ ∀ x ∈ S, 0 < f x := by
  by_cases hh : ∃ x ∈ S, 0 < f x
  · right
    refine hc.subset_left_of_subset_union
      (isOpen_lt (f := fun _ => (0:ℝ)) continuous_const hf.continuous)
      (isOpen_interior (s := {x | f x = 0})) ?_ ?_ hh
    · exact disjoint_left.mpr fun _ h1 h2 => h1.ne' (interior_subset h2)
    · intro x hx
      rcases (hn x hx).eq_or_lt with hz|hp
      · exact Or.inr (zero_near hf hV hs hn he hx hz.symm)
      · exact Or.inl hp
  exact Or.inl fun x hx => (hn x hx).eq_of_not_lt (fun hp => hh ⟨x,hx,hp⟩) |>.symm

lemma hopf_continuous (hf : ContDiff ℝ 2 f) (hV : Continuous V)
    {y : Pt} (h0 : f z = 0) (hne : z ≠ y)
    (hn : ∀ x, rad2 y x ≤ rad2 y z → 0 ≤ f x)
    (hp : ∀ x, rad2 y x < rad2 y z → 0 < f x)
    (he : ∀ x, rad2 y x < rad2 y z → lap f x ≤ V x * f x) :
    0 < fderiv ℝ f z (y-z) := by
  obtain ⟨q,_,hq⟩ := (compact_rad2 y (rad2 y z)).exists_isMaxOn
    ⟨z,show rad2 y z ≤ rad2 y z from le_rfl⟩ hV.continuousOn
  exact hopf (zero_lt_one.trans_le (le_max_left 1 (V q))) hf h0 hne hn hp (fun x hx =>
    (he x hx).trans (mul_le_mul_of_nonneg_right ((hq hx.le).trans (le_max_right _ _)) (hn _ hx.le)))

end Tangential

