module
public import Proofs.Endpoint.Quadratic

/-! Counting each minimum once, including one at the arclength origin. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {J : Line} {m r L : ℝ} {Y : Finset ℝ}

def Centers (J : Line) (m L : ℝ) (Y : Finset ℝ) :=
  ∀ z : ℝ, z ∈ Y ↔ z ∈ Ico 0 L ∧ J z = m
def disks (Y : Finset ℝ) (r : ℝ) := ⋃ z ∈ Y, Metric.ball z r
def outside (L : ℝ) (Y : Finset ℝ) (r : ℝ) := Icc (-r) (-r+L) \ disks Y r

lemma disks_open (Y : Finset ℝ) (r : ℝ) : IsOpen (disks Y r) :=
  isOpen_biUnion (fun _ _ => Metric.isOpen_ball)

lemma outside_compact (L : ℝ) (Y : Finset ℝ) (r : ℝ) : IsCompact (outside L Y r) :=
  isCompact_Icc.diff (disks_open Y r)

theorem centers (hs : ContDiff ℝ ∞ J) (hm : ∀ t, m ≤ J t)
    (hp : ∀ z, J z = m → 0 < coeff J z) (L : ℝ) : ∃ Y, Centers J m L Y := by
  let S := Icc 0 L ∩ {t | J t = m}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hs.continuous continuous_const)
  have hf : S.Finite := by
    apply hk.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hz
    have hb : Minimum J m z := ⟨hs,hz.2,hm⟩
    obtain ⟨V,hV,ho,hz'⟩ := mem_nhds_iff.mp (hb.isolated (hp z hz.2))
    refine ⟨V,ho,Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr ⟨hz',hz⟩)⟩
    exact hV hx.1 hx.2.2
  have hd : (Ico 0 L ∩ {t | J t = m}).Finite :=
    hf.subset (fun _ ht => ⟨Ico_subset_Icc_self ht.1,ht.2⟩)
  exact ⟨hd.toFinset,fun _ => hd.mem_toFinset⟩

lemma Centers.nonempty (hy : Centers J m L Y) (hl : 0 < L) (hp : Function.Periodic J L)
    (he : ∃ z, J z = m) : Y.Nonempty := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hl z 0
  rw [zero_add] at hn
  exact ⟨z-n • L,(hy _).mpr ⟨hn,((hp.zsmul n).sub_eq z).trans hz⟩⟩

structure Separated (L : ℝ) (Y : Finset ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < L
  upper : ∀ z ∈ Y, z+2*r < L
  disj : (Y : Set ℝ).Pairwise (Function.onFun Disjoint (fun z => Metric.ball z r))

lemma Centers.separated (hy : Centers J m L Y) (hl : 0 < L) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Separated L Y r := by
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ Y, z+2*r < L := by
    apply (eventually_all_finset Y).mpr
    intro z hz
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr ((hy z).mp hz).1.2))] with r hr
    linarith only [hr.2]
  have hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ Y, ∀ t ∈ Y, z ≠ t →
      Disjoint (Metric.ball z r) (Metric.ball t r) := by
    apply (eventually_all_finset Y).mpr
    intro z _
    apply (eventually_all_finset Y).mpr
    intro t _
    by_cases ht : z = t
    · exact Eventually.of_forall fun _ hn => (hn ht).elim
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr ht))] with r hr
    exact fun _ => Metric.ball_disjoint_ball (by linarith only [hr.2])
  filter_upwards [Ioo_mem_nhdsGT hl,hu,hd] with r hr h₁ h₂
  exact ⟨hr.1,hr.2,h₁,fun z hz t ht hne => h₂ z hz t ht hne⟩

lemma Centers.subset (hy : Centers J m L Y) (hs : Separated L Y r) :
    disks Y r ⊆ Icc (-r) (-r+L) := by
  intro t ht
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp ht
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hd
  exact ⟨by linarith only [hd.1,((hy _).mp hz).1.1],by linarith only [hd.2,hs.upper z hz]⟩

lemma Centers.exterior (hy : Centers J m L Y) (hs : Separated L Y r)
    (hp : Function.Periodic J L) {t : ℝ} (ht : t ∈ outside L Y r) : J t ≠ m := by
  intro he
  rcases lt_or_ge t 0 with hn|hn
  · have hz : t+L ∈ Y := (hy _).mpr ⟨⟨by linarith only [ht.1.1,hs.small],
      by linarith⟩,(hp t).trans he⟩
    linarith only [hs.upper _ hz,ht.1.1,hs.pos]
  have hz : t ∈ Y := (hy _).mpr ⟨⟨hn,by linarith only [ht.1.2,hs.pos]⟩,he⟩
  exact ht.2 (mem_iUnion₂.mpr ⟨t,hz,Metric.mem_ball_self hs.pos⟩)

end Tangential.PulseEnd
