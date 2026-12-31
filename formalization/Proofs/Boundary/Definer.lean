module
public import Proofs.Boundary.Sign

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {x : Pt} {f : Field}

lemma local_definer (hs : IsOpen S) (hf : Defines S x f) :
    ∃ g : Field, Sign S g ∧ ∀ᶠ z in 𝓝 x, z ∈ frontier S → Defines S z g := by
  obtain ⟨h₀,h₁,O,ho,hx,hc,he⟩ := hf
  obtain ⟨φ,hφ,h₁'⟩ := cut_at (ho.mem_nhds hx)
  have hφ' : Cut O (φ*φ) := hφ.times (fun _ _ => hφ.smooth.contDiffAt)
  let g := (φ*φ)*f
  have hg : Cut O g := hφ'.times (fun _ hm => hc.contDiffAt (ho.mem_nhds hm))
  have hsign : Sign S g := by
    refine ⟨hg.smooth,fun z hz => ?_,fun z hz => ?_⟩
    · by_cases ht : z ∈ tsupport g
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ((he z (hg.inside ht)).mp hz).le
      exact (image_eq_zero_of_notMem_tsupport ht).le
    by_cases ht : z ∈ tsupport g
    · exact mul_nonneg (mul_self_nonneg _) (not_lt.mp (mt (he z (hg.inside ht)).mpr hz))
    exact (image_eq_zero_of_notMem_tsupport ht).ge
  have hag : g =ᶠ[𝓝 x] f := h₁'.mono fun y h => by simp [g,h]
  have hd : fderiv ℝ g x (-grad f x) < 0 := by
    rw [hag.fderiv_eq]
    exact defining_inward ⟨h₀,h₁,O,ho,hx,hc,he⟩
  have hh := (hg.smooth.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const (c:=-grad f x))
  obtain ⟨V,hV,hvo,hvx⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and hag)
  refine ⟨g,hsign,?_⟩
  filter_upwards [hvo.mem_nhds hvx,hh.continuous.continuousAt.eventually (gt_mem_nhds hd)]
    with z hz hd'
  intro hm
  refine ⟨hsign.zero hs hm,mag_positive_of_deriv (hg.smooth.differentiable (by simp) z) hd',
    V,hvo,hz,hg.smooth.contDiffOn,fun p hp => ?_⟩
  rw [(hV hp).2]
  exact he p (hV hp).1

lemma Domain.combine (h : Domain S) :
    ∃ f : Field, Sign S f ∧ ∀ x ∈ frontier S, Defines S x f := by
  have hK := h.compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s:=S))
  suffices ∃ f : Field, Sign S f ∧ ∀ x ∈ frontier S, x ∈ frontier S → Defines S x f by
    obtain ⟨f,hf,he⟩ := this
    exact ⟨f,hf,fun x hx => he x hx hx⟩
  apply hK.induction_on (p:=fun K => ∃ f : Field, Sign S f ∧
    ∀ x ∈ K, x ∈ frontier S → Defines S x f)
  · exact ⟨0,⟨contDiff_const,fun _ _ => le_rfl,fun _ _ => le_rfl⟩,by simp⟩
  · rintro A B hab ⟨g,hg,he⟩
    exact ⟨g,hg,fun x hx => he x (hab hx)⟩
  · rintro A B ⟨f,hf,he⟩ ⟨g,hg,hd⟩
    refine ⟨f+g,hf.add hg,fun x hx hz => ?_⟩
    rcases hx with hx|hx
    · exact hf.defines_add hg h.opened hz (he _ hx hz)
    exact hf.add_defines hg h.opened hz (hd _ hx hz)
  intro z hz
  obtain ⟨f,hf⟩ := h.wall z hz
  obtain ⟨g,hg,he⟩ := local_definer h.opened hf
  exact ⟨_,mem_nhdsWithin_of_mem_nhds he, g,hg,fun _ hh => hh⟩

theorem Domain.definer (h : Domain S) :
    ∃ f : Field, Sign S f ∧ (∀ z, z ∈ S ↔ f z < 0) ∧
      ∀ x ∈ frontier S, Defines S x f := by
  obtain ⟨f,hf,he⟩ := h.combine
  obtain ⟨g,hg,hb,hs,_⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    h.opened isClosed_empty (empty_subset _)
  have hm : Sign S (-g) := by
    refine ⟨hg.neg,fun x _ => neg_nonpos.mpr (hb (mem_range_self x)).1,fun x hx => ?_⟩
    have hz : g x = 0 := not_not.mp fun hn => hx (hs ▸ (show x ∈ Function.support g from hn))
    simp [hz]
  refine ⟨f + -g,hf.add hm,fun z => ⟨fun hz => ?_,fun hz => ?_⟩,
    fun z hz => hf.defines_add hm h.opened hz (he z hz)⟩
  · have hn : g z ≠ 0 := show z ∈ Function.support g by rwa [hs]
    exact add_neg_of_nonpos_of_neg (hf.inside _ hz)
      (neg_neg_of_pos (lt_of_le_of_ne (hb (mem_range_self z)).1 hn.symm))
  exact by_contra fun hn => hz.not_ge ((hf.add hm).outside _ hn)

end Tangential.Wall
