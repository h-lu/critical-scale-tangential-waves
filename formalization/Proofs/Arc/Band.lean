module
public import Proofs.Arc.Basis

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma strip {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {K : Set X} (hc : IsCompact K) (P : X → Y → Prop)
    (hP : ∀ t ∈ K, ∀ᶠ z : X × Y in 𝓝 (t,0), P z.1 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ r : Y, ‖r‖ < δ → P t r := by
  let S := {p : X × Y | P p.1 p.2}
  have ht : K ×ˢ {(0:Y)} ⊆ interior S := by
    rintro ⟨t,r⟩ ⟨ht,hr⟩
    obtain rfl : r = 0 := hr
    exact mem_interior_iff_mem_nhds.mpr (hP t ht)
  obtain ⟨U,V,_,hv,hu,hz,hs⟩ := generalized_tube_lemma hc isCompact_singleton
    isOpen_interior ht
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hv 0 (hz (mem_singleton _))
  refine ⟨δ,hδ,fun t h r hr => ?_⟩
  have hm : r ∈ V := hb (by simpa only [Metric.mem_ball,dist_zero_right] using hr)
  exact interior_subset (hs (show (t,r) ∈ U ×ˢ V from ⟨hu h,hm⟩))

variable {g : Geometry}
@[simp] lemma tube_zero (g : Geometry) (t : ℝ) : g.tube t 0 = g.γ t := by
  rw [Geometry.tube,zero_smul,add_zero]

lemma tube_dist (b : Frame g) (y r : ℝ) : mag (g.tube y r-g.γ y) = |r| := by
  rw [Geometry.tube,add_sub_cancel_left,mag_scale,b.n_unit,mul_one]

namespace Frame
variable (b : Frame g)
include b

lemma reduce (t : ℝ) : ∃ y ∈ Icc 0 g.ell, g.γ y = g.γ t := by
  have h := b.periodic.image_Icc b.length 0
  rw [zero_add] at h
  exact (show g.γ t ∈ g.γ '' Icc 0 g.ell by rw [h];exact mem_range_self _)

lemma same_local (x y : ℝ) :
    ∀ᶠ z : Pt × Pt in 𝓝 ((x,y),0), g.tube z.1.1 z.2.1 = g.tube z.1.2 z.2.2 →
      g.γ z.1.1 = g.γ z.1.2 ∧ z.2.1 = z.2.2 := by
  let a : Pt × Pt → Pt := fun z => (z.1.1,z.2.1)
  let c : Pt × Pt → Pt := fun z => (z.1.2,z.2.2)
  have ha : Continuous a := by unfold a;fun_prop
  have hc : Continuous c := by unfold c;fun_prop
  by_cases he : g.γ x = g.γ y
  · obtain ⟨m,hm⟩ := (b.simple x y).mp he
    obtain ⟨V,hV,hi⟩ := b.local_inj x
    let D : Pt × Pt → Pt := fun z => (z.1.2+m*g.ell,z.2.2)
    have hd : Continuous D := by unfold D;fun_prop
    have hv : D ((x,y),0) = (x,0) := Prod.ext (by change y + m*g.ell = x;linarith) rfl
    have hh : Tendsto D (𝓝 ((x,y),0)) (𝓝 (x,0)) := hv ▸ hd.continuousAt (x:=((x,y),0))
    filter_upwards [ha.continuousAt (x:=((x,y),0)) hV,hh hV] with z h₁ h₂
    intro ht
    have heq : a z = D z := hi h₁ h₂
      (ht.trans (((b.tube_period z.2.2).int_mul m) z.1.2).symm)
    exact ⟨(congrArg (g.γ ∘ Prod.fst) heq).trans ((b.periodic.int_mul m) _),
      congrArg Prod.snd heq⟩
  have hne : (fun p : Pt => g.tube p.1 p.2) (a ((x,y),0)) ≠
      (fun p : Pt => g.tube p.1 p.2) (c ((x,y),0)) := by simpa [a,c] using he
  have hv := ((b.tube_smooth.continuous.comp ha).sub (b.tube_smooth.continuous.comp hc)).continuousAt
    (x:=((x,y),0)) |>.eventually_ne (sub_ne_zero.mpr hne)
  exact hv.mono fun _ h hn => (h (sub_eq_zero.mpr hn)).elim

end Frame

end Tangential.Arc
