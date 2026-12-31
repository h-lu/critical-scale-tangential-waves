module
public import Proofs.Shear.Implicit

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f : Field} {S O : Set Pt} {z : Pt}

lemma negative_side (hf : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ f p)
    (hd : fderiv ℝ f 0 (0,1) < 0) (hz : ∀ᶠ s in 𝓝 0, f (s,0) = 0) :
    ∀ᶠ p in 𝓝 0, f p < 0 ↔ p ∈ Flat.D := by
  have hc := (hf.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y:=((0,1):Pt)))
  have he : ∀ᶠ p in 𝓝 ((0,0):Pt), ContinuousAt f p ∧ dy f p < 0 := by
    filter_upwards [hf,hc.eventually (gt_mem_nhds hd)] with p hp hh
    exact ⟨hp.continuousAt,by rw [dy_eq (hp.differentiableAt (by simp))]; exact hh⟩
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp he
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  change ∀ᶠ p in 𝓝 ((0,0):Pt), _
  rw [nhds_prod_eq,eventually_prod_iff]
  refine ⟨_,hA.and hz,_,Ioo_mem_nhds ha hb,?_⟩
  intro s hs t ht
  have hh : StrictAntiOn (fun t => f (s,t)) (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    · intro r hr
      exact ((hAB hs.1 (hsub hr)).1.comp (continuousAt_const.prodMk_nhds
        continuousAt_id)).continuousWithinAt
    exact fun r hr => (hAB hs.1 (hsub (interior_subset hr))).2
  rw [← hs.2]
  exact hh.lt_iff_gt ht ⟨ha,hb⟩

lemma flatten_boundary (h : Defines S z f) :
    ∃ c : Shear, c.φ 0 = z ∧ ∀ᶠ p in 𝓝 0, c.φ p ∈ S ↔ p ∈ Flat.D := by
  obtain ⟨hz,hg,U,ho,hm,hs,he⟩ := h
  have hd := hs.contDiffAt (ho.mem_nhds hm)
  obtain ⟨a,ha⟩ := Axes.choose (hd.differentiableAt (by simp)) hg
  let L : Pt → Pt := fun p => a.rot p + z
  have hL : ContDiff ℝ ∞ L := a.rot.contDiff.add contDiff_const
  have hl : L 0 = z := by simp [L]
  have hu : ∀ᶠ p in 𝓝 0, L p ∈ U :=
    hL.continuous.continuousAt (ho.mem_nhds (hl.symm ▸ hm))
  have hF : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (f ∘ L) p :=
    hu.mono fun p hp => (hs.contDiffAt (ho.mem_nhds hp)).comp p hL.contDiffAt
  have h₀ : fderiv ℝ (f ∘ L) 0 (0,1) < 0 := by
    have hi : DifferentiableAt ℝ f (L 0) := by rw [hl]; exact hd.differentiableAt (by simp)
    rw [fderiv_comp _ hi (hL.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,hl,show fderiv ℝ L 0 = a.rot.toContinuousLinearMap from
        (a.rot.hasFDerivAt.add_const z).fderiv]
    exact ha
  obtain ⟨b,hb,hk,hb₀,heq⟩ := smooth_graph
    (by rw [Function.comp_apply,hl,hz] : (f ∘ L) 0 = 0) hF h₀.ne
  let c : Shear := ⟨a,z,b,hb,hk⟩
  have hc : c.φ 0 = z := by
    rw [c.apply];simp [c,hb₀]
  have hv : ∀ᶠ p in 𝓝 0, c.φ p ∈ U :=
    c.φ.continuous.continuousAt (ho.mem_nhds (by rwa [hc]))
  have hh : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (f ∘ c.φ) p :=
    hv.mono fun p hp => (hs.contDiffAt (ho.mem_nhds hp)).comp p c.direct.contDiffAt
  have hy : fderiv ℝ (f ∘ c.φ) 0 (0,1) < 0 := by
    have hi : DifferentiableAt ℝ f (c.φ 0) := by rw [hc]; exact hd.differentiableAt (by simp)
    rw [← dy_eq (hh.self_of_nhds.differentiableAt (by simp)),c.y_pull hi,hc]
    exact ha
  have hzero : ∀ᶠ s in 𝓝 0, (f ∘ c.φ) (s,0) = 0 := heq.mono fun s h => by
    rw [Function.comp_apply,c.apply,zero_add]; exact h
  refine ⟨c,hc,?_⟩
  filter_upwards [hv,negative_side hh hy hzero] with p hp hh'
  exact (he _ hp).trans hh'

end Tangential.Wall
