module
public import Proofs.Arc.Inject

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {x : Pt} {t δ : ℝ}

lemma Frame.distance_deriv (b : Frame g) (x : Pt) (t : ℝ) :
    HasDerivAt (fun y => mag (x-g.γ y)^2) (-2*dot2 (x-g.γ t) (deriv g.γ t)) t := by
  have hd := (b.smooth.differentiable (by simp) t).hasDerivAt.const_sub x
  have hu := (hasFDerivAt_fst (𝕜:=ℝ) (p:=x-g.γ t)).comp_hasDerivAt t hd
  have hv := (hasFDerivAt_snd (𝕜:=ℝ) (p:=x-g.γ t)).comp_hasDerivAt t hd
  simp only [mag_sq]
  convert! (hu.fun_pow 2).add (hv.fun_pow 2) using 1
  simp [dot2]
  ring

lemma Frame.contact (b : Frame g) (hm : ∀ s, mag (x-g.γ t) ≤ mag (x-g.γ s)) :
    ∃ r, x = g.tube t r ∧ |r| = mag (x-g.γ t) := by
  have hl : IsLocalMin (fun y => mag (x-g.γ y)^2) t :=
    Eventually.of_forall fun s => pow_le_pow_left₀ (mag_nonnegative _) (hm s) 2
  have he := hl.deriv_eq_zero
  rw [(b.distance_deriv x t).deriv] at he
  have hz : dot2 (x-g.γ t) (deriv g.γ t) = 0 := by linarith only [he]
  have hd := b.decomposition t (x-g.γ t)
  rw [hz,zero_smul,zero_add] at hd
  let r := dot2 (x-g.γ t) (g.normal t)
  have hr : x = g.tube t r := by
    unfold Geometry.tube r
    rw [hd,add_sub_cancel]
  exact ⟨r,hr,by conv_rhs => rw [hr,tube_dist b]⟩

lemma Frame.represent (b : Frame g) (x : Pt) :
    ∃ t r : ℝ, x = g.tube t r ∧ |r| = g.distCurve x := by
  obtain ⟨y,he,hm⟩ := b.nearest x
  obtain ⟨r,hr,hx⟩ := b.contact hm
  exact ⟨y,r,hr,hx.trans he⟩

lemma Frame.distance_exact (b : Frame g) (hi : Injects g δ)
    (t : ℝ) {r : ℝ} (hr : |r| < δ) : g.distCurve (g.tube t r) = |r| := by
  obtain ⟨y,s,he,hx⟩ := b.represent (g.tube t r)
  have hv := b.distance_le (g.tube t r) t
  rw [tube_dist b] at hv
  have hs := hx.trans_lt (hv.trans_lt hr)
  exact hx.symm.trans (congrArg abs (hi _ _ _ _ hr hs he).2.symm)

lemma Frame.unique (b : Frame g) (hi : Injects g δ)
    (t : ℝ) {r : ℝ} (hr : |r| < δ) (y : ℝ) (hy : mag (g.tube t r - g.γ y) = |r|) :
    SameAngle g.ell t y := by
  have he := b.distance_exact hi t hr
  have hm (s) : mag (g.tube t r - g.γ y) ≤ mag (g.tube t r - g.γ s) :=
    (hy.trans he.symm).trans_le (b.distance_le _ s)
  obtain ⟨s,hs,hm'⟩ := b.contact hm
  exact (b.simple _ _).mp (hi _ _ _ _ hr ((hm'.trans hy).trans_lt hr) hs).1

end Tangential.Arc
