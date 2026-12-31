module
public import Proofs.WaveLocal.Control

/-! A single Hessian bound from the finite cover of the closed Neumann domain. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

lemma bs_ae (hs : IsOpen S) (h : Patch S c P) {q : M} (he : ⇑q =ᵐ[μ (side P)] f) :
    ∀ᵐ z ∂μ (S ∩ (c.φ.symm ⁻¹' P)), backSquare c q z = f (c.φ.symm z)^2 := by
  have hh : (f ∘ c.φ.symm) ∘ c.φ =ᵐ[μ (side P)] ⇑q := by
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using he.symm
  filter_upwards [h.back_ae hs hh,
    ae_restrict_mem (hs.inter (h.opened.preimage c.φ.symm.continuous)).measurableSet]
    with z hz hm
  have hz' : c.φ.symm z ∈ Flat.D := (h.inside _ hm.2).mp (by
    rw [Homeomorph.apply_symm_apply]; exact hm.1)
  simp only [Function.comp_apply] at hz
  rw [backSquare,Function.comp_apply,indicator_of_mem hz',hz]

lemma local_control (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η)
    (hP : IsOpen P) (hsub : P ⊆ O) (hp : ∀ p ∈ P, ∀ᶠ w in 𝓝 p, η w = 1) :
    Control S (c.φ.symm ⁻¹' P) := by
  let A := gradD hs h hc (c.axes.rot.symm (1,0))
  let B := gradD hs h hc (c.axes.rot.symm (0,1))
  refine ⟨3*(‖A‖^2+‖B‖^2)+1,by positivity,?_⟩
  intro e u he hu
  let b : Field := fun p => 3 * (backSquare c (A e) p + backSquare c (B e) p)
  have hi := (bs_int c (A e)).1.integrableOn (s:=S)
  have hj := (bs_int c (B e)).1.integrableOn (s:=S)
  refine ⟨b,fun p => mul_nonneg (by norm_num)
    (add_nonneg (bs_nonneg _ _ _) (bs_nonneg _ _ _)), (hi.add hj).const_mul 3,?_,?_⟩
  · dsimp only [b]
    rw [integral_const_mul,integral_add hi hj]
    linarith only [bs_bound c A e,bs_bound c B e,sq_nonneg ‖e‖]
  have hx : ⇑(A e) =ᵐ[μ (side P)] dx (dx u ∘ c.φ) :=
    direction_ae hs h hc hP hsub hp he (1,0) (coord_smooth hs hu).1
      (by ext; simp [Wall.coord,dot2,jet])
  have hy : ⇑(B e) =ᵐ[μ (side P)] dx (dy u ∘ c.φ) :=
    direction_ae hs h hc hP hsub hp he (0,1) (coord_smooth hs hu).2
      (by ext; simp [Wall.coord,dot2,jet])
  have hq := h.smaller hP hsub
  filter_upwards [bs_ae hs hq hx,bs_ae hs hq hy,
    ae_restrict_mem (hs.inter (hP.preimage c.φ.symm.continuous)).measurableSet] with p ha hb hm
  have ht := hessian (p:=c.φ.symm p) (c:=c) hs hu
    (by rw [Homeomorph.apply_symm_apply]; exact hm.1)
  rw [Homeomorph.apply_symm_apply] at ht
  dsimp only [b]
  rwa [ha,hb]

lemma global_control (d : Domain S) : Control S (closure S) := by
  refine d.compact.induction_on (p:=Control S) (.empty S)
    (fun _ _ h h' => h'.mono h) (fun _ _ h k => h.union k) ?_
  intro z hz
  obtain ⟨c,O,h,ho⟩ := d.patch hz
  obtain ⟨η,hη,he⟩ := cut_at (h.opened.mem_nhds ho)
  obtain ⟨P,hP,hq,hm⟩ := mem_nhds_iff.mp (he.and
    (show ∀ᶠ p in 𝓝 (c.φ.symm z), p ∈ O from h.opened.mem_nhds ho))
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ((hq.preimage c.φ.symm.continuous).mem_nhds hm),
    local_control d.opened h hη hq (fun _ hp => (hP hp).2) (fun _ hp =>
      (hq.eventually_mem hp).mono fun _ hh => (hP hh).1)⟩

end Tangential.WaveLocal
