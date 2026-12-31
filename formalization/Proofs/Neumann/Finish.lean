module
public import Proofs.Neumann.Interior

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {S O : Set Pt} {a : SupField} {b : Jet} {F r s t : Field}

lemma Data.smooth_near (h : Data S O a b F) (hl : Law O b.1 F r s t)
    {p : Pt} (hp : p ∈ O) :
    ∃ P : Set Pt, IsOpen P ∧ p ∈ P ∧ P ⊆ O ∧ ∃ U : Field,
      b.1 =ᵐ[μ (side P)] U ∧ ContDiffOn ℝ ∞ U (rim P) ∧
      ∀ s : ℝ, (s,0) ∈ P →
        fderivWithin ℝ U (rim P) (s,0) (-a (s,0),1+(a (s,0))^2) = 0 := by
  obtain ⟨η,hη,h₁⟩ := cut_at (h.patch.opened.mem_nhds hp)
  obtain ⟨P,he,hP,hm⟩ := mem_nhds_iff.mp (h₁.and
    (show ∀ᶠ z in 𝓝 p, z ∈ O from h.patch.opened.mem_nhds hp))
  have hs : P ⊆ O := fun _ hz => (he hz).2
  have ho : ∀ z ∈ P, ∀ᶠ q in 𝓝 z, η q = 1 := fun _ hz =>
    (hP.eventually_mem hz).mono fun _ hh => (he hh).1
  obtain ⟨ζ,hζ,hp'⟩ := hη.pad h.patch.opened
  obtain ⟨w,hw⟩ := h.element hη
  obtain ⟨u,hu⟩ := h.element hζ
  obtain ⟨f,hf⟩ := h.source hη
  have hh := h.rich hl hη hw
  have hu' := h.rich hl hζ hu
  have hcore := law_core (a:=a) hP hs hl hη ho hu hp' hw hh hf
  have hw' := hw
  rw [← chop_chop b hη hp'] at hw'
  have ht := problem h.patch.opened hη hu hw' hf (h.patch.localize hη hp' h.weak)
  have hf' : R f := fun n => hl.load h.patch.opened hη hζ hp' hu.val (hu' n) hf
  have hr (n) := loads hη h.moving (hu' n) (hf' n)
  obtain ⟨Q,hQ,hz,_⟩ := ht.regular hP h.moving h.coeff.contDiffOn hh
    (fun n => (hr n).1)
    (fun n => (hr n).2.1.down (Nat.le_succ _))
    (fun n => (hr n).2.2.down (Nat.le_succ _)) hcore
  refine ⟨P,hP,hm,hs,read w,?_,hQ.smooth,fun s hsp => hQ.wall ⟨?_,hsp⟩ (hz s)⟩
  · filter_upwards [on_side P (hw.val.symm.trans (hh 1).read),
      ae_restrict_mem (side_open hP).measurableSet] with z hz' hd
    exact (chop_on b (ho z hd.2)).1.symm.trans hz'
  rw [closure_D]; exact le_refl (0:ℝ)

end Flat

end Tangential.Wall
