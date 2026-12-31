module
public import Proofs.WaveJoint.Increase

/-! Joint regularity up to the original physical boundary. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

theorem boundary {g : Geometry} (d : Family g Y₀ Y₁ u v) :
    ContDiffOn ℝ ∞ (Function.uncurry Y₁) (univ ×ˢ g.closed) := by
  rintro ⟨t,z⟩ hz
  obtain ⟨c,O,h,ho⟩ := (Wall.domain d.geo).patch hz.2
  obtain ⟨P,hP,hz',hs,U,Q,hU,hQ,he,hf⟩ := d.patch h ho
  have hp := h.smaller hP hs
  have hl := upgrade hP hU hQ (d.pull_smooth c)
    (d.linear.comp c.direct.contDiffOn hp.rim_map)
    (d.quadratic.comp c.direct.contDiffOn hp.rim_map) hf
  let K := (univ : Set ℝ) ×ˢ (closure g.Ω ∩ (c.φ.symm ⁻¹' P))
  have hh : MapsTo (fun p : ℝ × Pt => (p.1,c.φ.symm p.2)) K (box P) :=
    fun _ hm => ⟨mem_univ _,hp.back_map hm.2⟩
  have hr := hl.comp (contDiffOn_fst.prodMk (c.back.contDiffOn.comp
    contDiffOn_snd (mapsTo_univ _ _))) hh
  have hi : ContDiffOn ℝ ∞ (Function.uncurry Y₁) K := by
    apply hr.congr
    intro p hm
    have hb := he p.1 (hp.back_map hm.2)
    rw [Function.comp_apply,Homeomorph.apply_symm_apply] at hb
    exact hb
  apply (hi (t,z) ⟨mem_univ _,hz.2,hz'⟩).mono_of_mem_nhdsWithin
  have hm : ∀ᶠ p : ℝ × Pt in 𝓝 (t,z), c.φ.symm p.2 ∈ P :=
    (c.φ.symm.continuous.comp continuous_snd).continuousAt.eventually (hP.eventually_mem hz')
  filter_upwards [self_mem_nhdsWithin,hm.filter_mono nhdsWithin_le_nhds]
    with p ha hb using ⟨ha.1,ha.2,hb⟩

lemma interior_next (hs : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry Y₀) (univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (Function.uncurry (phaseDeriv Y₀)) (univ ×ˢ S) := by
  have ho := isOpen_univ.prod (s:=(univ : Set ℝ)) hs
  apply ((hu.fderiv_of_isOpen ho (by simp : ∞+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c:=((1,0) : ℝ × Pt)))).congr
  intro p hp
  have he := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  exact (he.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,p.2)) p.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ p.2))).deriv

lemma interior_jet (hs : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry Y₀) (univ ×ˢ closure S)) (i : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (phaseJet Y₀ i t) S := by
  have ht : ContDiffOn ℝ ∞ (Function.uncurry Y₀) (univ ×ˢ S) :=
    hu.mono (Set.prod_mono_right subset_closure)
  suffices ContDiffOn ℝ ∞ (Function.uncurry (phaseJet Y₀ i)) (univ ×ˢ S) from
    this.comp (f:=fun p => (t,p)) (by fun_prop) (fun _ hp => ⟨mem_univ _,hp⟩)
  clear hu
  induction i generalizing Y₀ with
  | zero => rwa [phase_zero]
  | succ i ih => rw [phase_next]; exact ih (interior_next hs ht)

end Tangential.WaveJoint
