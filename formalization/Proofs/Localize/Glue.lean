module
public import Proofs.Localize.Mass

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u v F : Field} {b : Jet} {f : H S} {w : graph S}

lemma eq_on_closure (hs : IsOpen S) (hu : ContinuousOn u (closure S))
    (hv : ContinuousOn v (closure S)) (he : u =ᵐ[μ S] v) : EqOn u v (closure S) := by
  have hh := Flat.pointwise hs he (hu.mono subset_closure) (hv.mono subset_closure)
  intro p hp
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  exact tendsto_nhds_unique_of_eventuallyEq ((hu p hp).mono subset_closure)
    ((hv p hp).mono subset_closure) (eventually_mem_nhdsWithin.mono fun _ h => hh h)

lemma Domain.glue (h : Domain S) (hl : ∀ p ∈ closure S, ∃ O : Set Pt, ∃ V : Field,
    IsOpen O ∧ p ∈ O ∧ Continuous V ∧ u =ᵐ[μ (S ∩ O)] V) :
    ∃ U : Field, ContinuousOn U (closure S) ∧ u =ᵐ[μ S] U := by
  classical
  choose! O G hg using hl
  let U : Field := fun p => G p p
  have he (p : Pt) (hp : p ∈ closure S) : EqOn U (G p) (closure S ∩ O p) := by
    intro z hz
    obtain ⟨hv,hm,hc,hz'⟩ := hg z hz.1
    obtain ⟨ho,_,hd,hp'⟩ := hg p hp
    have ht : (G z) =ᵐ[μ ((O z ∩ O p) ∩ S)] G p := EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (t:=S ∩ O z)
        (fun _ hh => ⟨hh.2,hh.1.1⟩) hz'.symm)
      (ae_restrict_of_ae_restrict_of_subset (t:=S ∩ O p)
        (fun _ hh => ⟨hh.2,hh.1.2⟩) hp')
    exact (Flat.pointwise ((hv.inter ho).inter h.opened) ht
      hc.continuousOn hd.continuousOn).closure hc hd
      ((hv.inter ho).inter_closure ⟨⟨hm,hz.2⟩,hz.1⟩)
  refine ⟨U,fun p hp => ?_,?_⟩
  · obtain ⟨ho,hp',hc,_⟩ := hg p hp
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp')]
      with z hz hh using he p hp ⟨hz,hh⟩
  suffices ∀ᵐ z ∂μ (S ∩ closure S), u z = U z by
    rwa [inter_eq_self_of_subset_left subset_closure] at this
  apply h.compact.induction_on (p:=fun K => ∀ᵐ z ∂μ (S ∩ K), u z = U z)
  · simp
  · intro A B hab hh
    exact ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right S hab) hh
  · intro A B ha hb
    rw [inter_union_distrib_left,ae_restrict_union_iff]
    exact ⟨ha,hb⟩
  intro p hp
  obtain ⟨ho,hm,_,ha⟩ := hg p hp
  refine ⟨O p,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm),?_⟩
  filter_upwards [ha,ae_restrict_mem (h.opened.inter ho).measurableSet] with z hz hh
  exact hz.trans (he p hp ⟨subset_closure hh.1,hh.2⟩).symm

lemma Domain.representative (h : Domain S) (hb : HOne S b) (hf : L S F)
    (he : equation S b F) : ∃ U : Field, ContinuousOn U (closure S) ∧ b.1 =ᵐ[μ S] U := by
  apply h.glue
  intro p hp
  obtain ⟨c,O,ho,hm⟩ := h.patch hp
  obtain ⟨P,hP,h₁,h₂,U,hU⟩ := (ho.data h.opened hb hf he).near hm
  exact ⟨c.φ.symm ⁻¹' P,(U : Field) ∘ c.φ.symm,hP.preimage c.φ.symm.continuous,h₁,
    U.continuous.comp c.φ.symm.continuous,(ho.smaller hP h₂).back_ae h.opened hU⟩

lemma Domain.continuous (h : Domain S) (he : Poisson w f) :
    ∃ U : Field, ContinuousOn U (closure S) ∧ ⇑(J S w) =ᵐ[μ S] U :=
  h.representative (represents w).form (Lp.memLp f)
    ((poisson_iff (represents w) EventuallyEq.rfl).mp he)

lemma Domain.resolvent (h : Domain S) (f : H S) :
    ∃ U : Field, ContinuousOn U (closure S) ∧ ⇑(J S (inverse S f)) =ᵐ[μ S] U :=
  h.continuous (inverse_poisson f)

end Tangential.Wall
