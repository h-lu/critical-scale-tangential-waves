module
public import Proofs.Resolvent.Compact

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {x v : Pt} {f u : Field}

lemma defining_smooth (hf : Defines S x f) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨_,_,U,ho,hx,hc,_⟩ := hf
  exact hc.contDiffAt (ho.mem_nhds hx)

lemma defining_deriv (hf : Defines S x f) : DifferentiableAt ℝ f x :=
  (defining_smooth hf).differentiableAt (by simp)

lemma defining_inward (hf : Defines S x f) :
    fderiv ℝ f x (-grad f x) < 0 := by
  rw [map_neg,neg_lt_zero,gradient_apply (defining_deriv hf)]
  exact Real.sqrt_pos.mp hf.2.1

lemma enter (hf : Defines S x f) (hv : fderiv ℝ f x v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ S := by
  have ht := ((defining_deriv hf).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  obtain ⟨hz,_,U,ho,hx,_,he⟩ := hf
  have hp : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,hp (ho.mem_nhds hx),ht (gt_mem_nhds hv)]
    with t hs hu hh
  rw [he _ hu]
  change t⁻¹ * (f (x+t • v) - f x) < 0 at hh
  rw [hz,sub_zero] at hh
  exact neg_of_mul_neg_right hh (inv_nonneg.mpr (le_of_lt hs))

lemma cone (hf : Defines S x f) (hv : fderiv ℝ f x v < 0) :
    v ∈ posTangentConeAt (closure S) x :=
  mem_posTangentConeAt_of_frequently_mem ((enter hf hv).mono fun _ hm => subset_closure hm).frequently

lemma Domain.unique (h : Domain S) : UniqueDiffOn ℝ (closure S) := by
  intro x hx
  by_cases hi : x ∈ S
  · exact uniqueDiffWithinAt_of_mem_nhds (mem_of_superset (h.opened.mem_nhds hi) subset_closure)
  obtain ⟨f,hf⟩ := h.wall x ⟨hx,fun hh => hi (interior_subset hh)⟩
  have he : Submodule.span ℝ (tangentConeAt ℝ (closure S) x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨-grad f x,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(fderiv ℝ f x).continuous.continuousAt.eventually
      (gt_mem_nhds (defining_inward hf))] with v hv
    exact Submodule.subset_span (tangentConeAt_mono_field (cone hf hv))
  rw [uniqueDiffWithinAt_iff,he]
  simp [hx]

lemma normal_zero (hn : Neumann S u) (hx : x ∈ frontier S) (hf : Defines S x f) :
    fderivWithin ℝ u (closure S) x (grad f x) = 0 := by
  have he := hn x hx f hf
  rw [map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hf.2.1.ne')

end Tangential.Wall
