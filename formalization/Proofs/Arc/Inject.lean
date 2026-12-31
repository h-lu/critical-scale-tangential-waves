module
public import Proofs.Arc.Band

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry}

def Injects (g : Geometry) (δ : ℝ) :=
  ∀ x y r s, |r| < δ → |s| < δ → g.tube x r = g.tube y s →
    g.γ x = g.γ y ∧ r = s

lemma tube_congr {x y : ℝ} (h : g.γ x = g.γ y) (r : ℝ) : g.tube x r = g.tube y r := by
  simp only [Geometry.tube,Geometry.normal,Geometry.κ,h]

lemma Frame.injects (b : Frame g) : ∃ δ : ℝ, 0 < δ ∧ Injects g δ := by
  let I := Icc (0:ℝ) g.ell
  have hc : IsCompact I := isCompact_Icc
  obtain ⟨δ,hδ,hi⟩ := strip (hc.prod hc) (fun p (q : Pt) => g.tube p.1 q.1 = g.tube p.2 q.2 →
    g.γ p.1 = g.γ p.2 ∧ q.1 = q.2) (fun p _ => b.same_local p.1 p.2)
  refine ⟨δ,hδ,fun x y r s hr hs he => ?_⟩
  obtain ⟨u,hu,hx⟩ := b.reduce x
  obtain ⟨v,hv,hy⟩ := b.reduce y
  have ht : ‖((r,s):Pt)‖ < δ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt hr hs
  rw [← hx,← hy]
  exact hi (u,v) ⟨hu,hv⟩ (r,s) ht ((tube_congr hx _).trans (he.trans (tube_congr hy _).symm))

lemma continuous_mag : Continuous mag := by unfold mag dot2;fun_prop

lemma Frame.nearest (b : Frame g) (x : Pt) :
    ∃ t, mag (x-g.γ t) = g.distCurve x ∧ ∀ s, mag (x-g.γ t) ≤ mag (x-g.γ s) := by
  have hc : Continuous (fun p => mag (x-p)) :=
    continuous_mag.comp (continuous_const.sub continuous_id)
  obtain ⟨p,hp,hmin⟩ := b.compact.exists_isMinOn ⟨_,b.curve 0⟩ hc.continuousOn
  obtain ⟨t,rfl⟩ := b.shape ▸ hp
  refine ⟨t,?_,fun s => hmin (b.curve s)⟩
  have hi : IsLeast ((fun a => mag (x-a)) '' g.curve) (mag (x-g.γ t)) := by
    refine ⟨mem_image_of_mem _ (b.curve t),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmin hz
  exact hi.csInf_eq.symm

lemma Frame.distance_le (b : Frame g) (x : Pt) (t : ℝ) : g.distCurve x ≤ mag (x-g.γ t) := by
  obtain ⟨_,ht,h⟩ := b.nearest x
  exact ht ▸ h t

lemma Frame.distance_nonneg (b : Frame g) (x : Pt) : 0 ≤ g.distCurve x := by
  obtain ⟨t,ht,_⟩ := b.nearest x
  exact ht ▸ mag_nonnegative _

end Tangential.Arc
