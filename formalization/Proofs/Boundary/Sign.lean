module
public import Proofs.Boundary.Cone

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S K : Set Pt} {x : Pt} {f g : Field}

structure Sign (S : Set Pt) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  inside : ∀ x ∈ S, f x ≤ 0
  outside : ∀ x ∉ S, 0 ≤ f x

lemma Sign.cl (h : Sign S f) : ∀ x ∈ closure S, f x ≤ 0 :=
  fun _ hx => closure_minimal (show S ⊆ {x | f x ≤ 0} from fun x => h.inside x)
    (isClosed_le h.smooth.continuous continuous_const) hx

lemma Sign.zero (h : Sign S f) (ho : IsOpen S) (hx : x ∈ frontier S) : f x = 0 :=
  le_antisymm (h.cl x hx.1) (h.outside x (fun hi => hx.2 (ho.interior_eq.symm ▸ hi)))

lemma Sign.add (hf : Sign S f) (hg : Sign S g) : Sign S (f+g) :=
  ⟨hf.smooth.add hg.smooth,fun x hx => add_nonpos (hf.inside x hx) (hg.inside x hx),
    fun x hx => add_nonneg (hf.outside x hx) (hg.outside x hx)⟩

lemma mag_positive_of_deriv {v : Pt} (hd : DifferentiableAt ℝ f x)
    (hv : fderiv ℝ f x v < 0) : 0 < mag (grad f x) := by
  apply lt_of_lt_of_le _ (norm_le_mag _)
  apply norm_pos_iff.mpr
  intro he
  rw [gradient_apply hd,he] at hv
  simp [dot2] at hv

lemma Sign.defines_add (hf : Sign S f) (hg : Sign S g) (ho : IsOpen S)
    (hx : x ∈ frontier S) (hd : Defines S x f) : Defines S x (f+g) := by
  have hm : IsMaxOn g (closure S) x :=
    fun y hy => (hg.cl y hy).trans_eq (hg.zero ho hx).symm
  have hf' := hf.smooth.differentiable (by simp) x
  have hg' := hg.smooth.differentiable (by simp) x
  have he := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hg'.hasFDerivAt.hasFDerivWithinAt
    (cone hd (defining_inward hd))
  refine ⟨(hf.add hg).zero ho hx,mag_positive_of_deriv (hf'.add hg') (v:=-grad f x) ?_,?_⟩
  · rw [fderiv_add hf' hg',add_apply]
    exact add_neg_of_neg_of_nonpos (defining_inward hd) he
  obtain ⟨_,_,U,hu,hx',_,hs⟩ := hd
  refine ⟨U,hu,hx',(hf.add hg).smooth.contDiffOn,fun z hz => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact add_neg_of_neg_of_nonpos ((hs z hz).mp h) (hg.inside _ h)
  exact by_contra fun hn => h.not_ge ((hf.add hg).outside z hn)

lemma Sign.add_defines (hf : Sign S f) (hg : Sign S g) (ho : IsOpen S)
    (hx : x ∈ frontier S) (hd : Defines S x g) : Defines S x (f+g) := by
  rw [add_comm]
  exact hg.defines_add hf ho hx hd

end Tangential.Wall
