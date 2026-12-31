module
public import Proofs.SmoothLimit.Norm

/-! Insensitivity of convergence on the expanding domains to auxiliary extensions. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

variable {F G : ℕ → Field} {f g : Field} {σ : ℕ → ℕ}

def Agreement (F G : ℕ → Field) :=
  ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ x, mag x ≤ R → F n =ᶠ[𝓝 x] G n

lemma Agreement.point (h : Agreement F G) (x : Pt) :
    (fun n => F n x) =ᶠ[atTop] fun n => G n x := by
  filter_upwards [h (mag x+1) (by have : 0 ≤ mag x := sqrt_nonneg _; positivity)]
    with n hn using (hn x (lt_add_one _).le).self_of_nhds

lemma Agreement.congr (h : Agreement F G) (hf : LocalSmooth F f) : LocalSmooth G f := by
  refine ⟨hf.1,fun k R ε hR hε => ?_⟩
  filter_upwards [h R hR,hf.2 k R ε hR hε] with n hn hm x hx
  have he := hn x hx
  refine ⟨(hm x hx).1.congr_of_eventuallyEq he.symm,?_⟩
  rw [← ((he.sub (EventuallyEq.refl _ f)).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  exact (hm x hx).2

lemma Agreement.subseq (h : Agreement F G) (hs : Tendsto σ atTop atTop) :
    Agreement (F ∘ σ) (G ∘ σ) := fun R hR => hs.eventually (h R hR)

lemma subseq (h : LocalSmooth F f) (hs : Tendsto σ atTop atTop) : LocalSmooth (F ∘ σ) f :=
  ⟨h.1,fun k R ε hR hε => hs.eventually (h.2 k R ε hR hε)⟩

lemma follows (h : LocalSmooth F f) : Follows F f := by
  intro p a ha
  have hn := ha.norm
  have he : Tendsto (fun n => F n (a n) - f (a n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_order.2
    refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _),fun ε hε => ?_⟩
    filter_upwards [hn.eventually (ge_mem_nhds (lt_add_one _)),
      h.2 0 (2*(‖p‖+1)) ε (by positivity) hε] with n hn ht
    have hi := ht (a n) ((mag_le_norm _).trans (by linarith only [hn]))
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using hi.2
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using he.add (h.1.continuous.continuousAt.tendsto.comp ha)

lemma unique (h : LocalSmooth F f) (k : LocalSmooth F g) : f = g :=
  funext fun x => tendsto_nhds_unique ((follows h).point x) ((follows k).point x)

end Tangential.SmoothLimit

