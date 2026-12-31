module
public import Proofs.Neumann.Polynomial

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {S O P : Set Pt} {a : SupField} {b : Jet} {F r s t η ζ : Field}
  {u w : V} {f : M}

lemma Data.rich (h : Data S O a b F) (hl : Law O b.1 F r s t)
    (hc : Cut O η) (hw : Rep w (chop η b)) : Rich w := by
  intro n
  induction n generalizing η w with
  | zero => exact high_zero _
  | succ n ih =>
    obtain ⟨ζ,hζ,hp⟩ := hc.pad h.patch.opened
    obtain ⟨u,hu⟩ := h.element hζ
    obtain ⟨g,hg⟩ := h.source hc
    have hh := ih hζ hu
    exact h.gain hc hp hu hw hg hh (hl.load h.patch.opened hc hζ hp hu.val hh hg)

def shiftedPoly (r s t U : Field) := poly r s t U + U

lemma law_core (hP : IsOpen P) (hp : P ⊆ O) (h : Law O b.1 F r s t)
    (hc : Cut O η) (he : ∀ p ∈ P, ∀ᶠ z in 𝓝 p, η z = 1)
    (hu : Rep u (chop ζ b)) (hp' : Padded η ζ) (hw : Rep w (chop η b))
    (hh : Rich w) (hf : ⇑f =ᵐ[μ D] η*F) :
    Core P (shiftedPoly r s t) w (ordinary a hc u f) (gx a hc u) (gy a hc u) := by
  have hs : rim P ⊆ rim O := fun _ hz => ⟨hz.1,hp hz.2⟩
  have hzero (p : Pt) (hm : p ∈ P) :
      η p = 1 ∧ first a hc p = 0 ∧ second a hc p = 0 ∧ dy η p = 0 ∧ ζ p = 1 := by
    obtain ⟨h₀,h₁,h₂⟩ := one_jet (he p hm)
    have h₃ : p ∈ tsupport η :=
      subset_tsupport _ (show η p ≠ 0 by rw [h₀];norm_num)
    simp only [second_apply,first_apply,h₀,h₁,h₂,(hp' p h₃).self_of_nhds,
      mul_zero,sub_zero,and_self]
  refine ⟨?_,?_,?_,?_⟩
  · intro n v hv
    exact (polynomial_load hP (h.free.mono hs) (h.linear.mono hs)
      (h.quadratic.mono hs) hv).add hv hP
  · have h₁ := mult_rep hc.weight hu.val
    have h₂ := mult_ae (first a hc) (tangent a u)
    have h₃ := mult_ae hc.y.weight (y u)
    have hi : ⇑(ordinary a hc u f) =ᵐ[μ D] η*F + (hc.weight : Field)*(chop ζ b).1 -
        (first a hc : Field)*⇑(tangent a u) - (hc.y.weight : Field)*⇑(y u) :=
      (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans
        (((Lp.coeFn_add ..).trans (hf.add h₁)).sub h₂)).sub h₃)
    have ho : side P ⊆ side O := fun _ hz => ⟨hz.1,hp hz.2⟩
    filter_upwards [on_side P hi,on_side P ((hh 1).read.symm.trans hw.val),
      ae_restrict_mem (side_open hP).measurableSet,
      ae_restrict_of_ae_restrict_of_subset ho h.eq] with p hq hv hm hf'
    obtain ⟨e₀,e₁,_,e₂,e₃⟩ := hzero p hm.2
    change read w p = η p * b.1 p at hv
    rw [e₀,one_mul] at hv
    simp only [hq,hf',shiftedPoly,poly,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      chop,Cut.apply,e₀,e₁,e₂,e₃,hv,one_mul,zero_mul,sub_zero]
  · filter_upwards [on_side P (mult_ae (first a hc) (j u)),
      ae_restrict_mem (side_open hP).measurableSet] with p hh hm
    exact hh.trans (by rw [Pi.mul_apply,(hzero p hm.2).2.1,zero_mul,Pi.zero_apply])
  filter_upwards [on_side P (mult_ae (second a hc) (j u)),
    ae_restrict_mem (side_open hP).measurableSet] with p hh hm
  exact hh.trans (by rw [Pi.mul_apply,(hzero p hm.2).2.2.1,zero_mul,Pi.zero_apply])

end Flat

end Tangential.Wall
