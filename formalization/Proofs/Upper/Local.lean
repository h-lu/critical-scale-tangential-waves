module
public import Proofs.Upper.Order

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u v : Field} {x y z : Pt} {M : ℝ}

lemma local_dx (he : u =ᶠ[𝓝 x] v) : dx u x = dx v x := by
  have ht : Tendsto (fun t => (t,x.2)) (𝓝 x.1) (𝓝 x) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (he.comp_tendsto ht).deriv_eq

lemma local_dy (he : u =ᶠ[𝓝 x] v) : dy u x = dy v x := by
  have ht : Tendsto (fun t => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (he.comp_tendsto ht).deriv_eq

lemma local_lap (he : u =ᶠ[𝓝 x] v) : lap u x = lap v x := by
  have hx : dx u =ᶠ[𝓝 x] dx v := he.eventuallyEq_nhds.mono fun _ => local_dx
  have hy : dy u =ᶠ[𝓝 x] dy v := he.eventuallyEq_nhds.mono fun _ => local_dy
  simp only [lap,Pi.add_apply,local_dx hx,local_dy hy]

lemma rad2_le_dist (h : rad2 y x ≤ rad2 y z) : dist x y ≤ 2 * dist z y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (norm_le_mag (x-y)).trans
  apply le_trans _ (mag_le_norm (z-y))
  apply le_of_sq_le_sq _ (show 0 ≤ mag (z-y) from Real.sqrt_nonneg _)
  rw [mag_sq,mag_sq]
  exact h

lemma rad2_interior (hs : IsOpen S) (hz : z ∈ S) :
    ∀ᶠ y in 𝓝 z, {x | rad2 y x ≤ rad2 y z} ⊆ S := by
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp hs z hz
  filter_upwards [Metric.ball_mem_nhds z (show 0 < r/3 by positivity)] with y hy
  intro x hx
  refine hh (Metric.mem_ball.mpr ?_)
  have h := rad2_le_dist hx
  rw [dist_comm z] at h
  linarith only [h,dist_triangle x y z,Metric.mem_ball.mp hy]

lemma local_hopf (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S))
    (hM : 0 < M) (h₀ : ∀ p ∈ S, 0 ≤ u p) (hl : ∀ p ∈ S, lap u p ≤ M*u p)
    (hz : u z = 0) (hy : {x | rad2 y x ≤ rad2 y z} ⊆ S) : u y = 0 := by
  obtain ⟨φ,hφ,hφ'⟩ := cut_exists d.opened (compact_rad2 y _) hy
  let f : Field := φ*u
  have hs : ContDiff ℝ ∞ f := (hφ.times (f:=u) fun p hp =>
    hu.contDiffAt (mem_of_superset (d.opened.mem_nhds hp) subset_closure)).smooth
  have he (p) (hp : rad2 y p ≤ rad2 y z) : f =ᶠ[𝓝 p] u := by
    filter_upwards [hφ' _ hp] with t ht
    simp [f,ht]
  have hf (p) (hp : rad2 y p ≤ rad2 y z) : 0 ≤ f p :=
    (he _ hp).eq_of_nhds.symm ▸ h₀ p (hy hp)
  by_contra hne
  let K := {p | rad2 y p ≤ rad2 y z} ∩ {p | f p = 0}
  have hc : IsCompact K :=
    (compact_rad2 y _).inter_right (isClosed_eq hs.continuous continuous_const)
  have hez : f z = 0 := (he z le_rfl).eq_of_nhds.trans hz
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨z,show rad2 y z ≤ rad2 y z from le_rfl,hez⟩ (smooth_rad2 y).continuous.continuousOn
  have hpz : rad2 y p ≤ rad2 y z := hp.1
  have hp0 : f p = 0 := hp.2
  have hpy : p ≠ y := by
    rintro rfl
    exact hne ((he _ hpz).eq_of_nhds.symm.trans hp0)
  have hstrict : ∀ x, rad2 y x < rad2 y p → 0 < f x := fun x hx =>
    (hf _ (hx.le.trans hpz)).lt_of_ne fun heq => hx.not_ge (hmin ⟨hx.le.trans hpz,heq.symm⟩)
  have ht := hopf hM (hs.of_le (by simp)) hp0 hpy
    (fun x hx => hf _ (hx.trans hpz)) hstrict (fun x hx => by
      have hv := he x (hx.le.trans hpz)
      rw [local_lap hv,hv.eq_of_nhds]
      exact hl x (hy (hx.le.trans hpz)))
  have hm : IsLocalMin f p := by
    filter_upwards [he p hpz,d.opened.mem_nhds (hy hpz)] with t ht ht'
    rw [hp0,ht]
    exact h₀ _ ht'
  rw [hm.fderiv_eq_zero] at ht
  exact lt_irrefl (0:ℝ) ht

end Tangential.Wall
