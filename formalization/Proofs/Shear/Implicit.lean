module
public import Proofs.Shear.Energy

public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma smooth_inverse {F : Pt → Pt} {L : Pt ≃L[ℝ] Pt} (hz : F 0 = 0)
    (hf : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ F p) (hd : HasFDerivAt F L.toContinuousLinearMap 0) :
    ∃ G : Pt → Pt, G 0 = 0 ∧ ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ G p ∧ F (G p) = p := by
  have h := hf.self_of_nhds
  let e := h.toOpenPartialHomeomorph F hd (by simp)
  have he : ⇑e = F := h.toOpenPartialHomeomorph_coe hd (by simp)
  have hs : 0 ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ht : (0:Pt) ∈ e.target := by simpa [hz] using
    (show F 0 ∈ e.target from e.map_source hs)
  have hin : e.symm 0 = 0 := by simpa only [he,hz] using e.left_inv hs
  have hi : ∀ᶠ z in 𝓝 0, (fderiv ℝ F z).IsInvertible := by
    have hu : (fderiv ℝ F 0).IsInvertible := ⟨L,hd.fderiv.symm⟩
    exact (h.continuousAt_fderiv (by simp))
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hu)
  have hc : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [hin] using (e.continuousAt_symm ht).tendsto
  refine ⟨e.symm,hin,?_⟩
  filter_upwards [hc.eventually hf,hc.eventually hi,e.open_target.mem_nhds ht] with z hz' hi' ht'
  obtain ⟨A,hA⟩ := hi'
  have hd' : HasFDerivAt F A.toContinuousLinearMap (e.symm z) := by
    rw [hA]; exact (hz'.differentiableAt (by simp)).hasFDerivAt
  exact ⟨e.contDiffAt_symm (f₀':=A) ht' (by rw [he];exact hd') (by rw [he];exact hz'),
    by rw [← he];exact e.right_inv ht'⟩

lemma smooth_graph {f : Field} (hz : f 0 = 0) (hf : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ f p)
    (hd : fderiv ℝ f 0 (0,1) ≠ 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, f (s,b s) = 0 := by
  let r := (fderiv ℝ f 0 (0,1))⁻¹
  let F : Pt → Pt := fun p => (p.1,r * f p)
  let L := r • fderiv ℝ f 0
  have he (t : ℝ) : L (0,t) = t := by
    rw [show ((0,t):Pt) = t • ((0,1):Pt) by ext <;> simp, map_smul]
    change t*(r*fderiv ℝ f 0 (0,1)) = _
    rw [show r*fderiv ℝ f 0 (0,1) = 1 from inv_mul_cancel₀ hd,mul_one]
  have hd' : HasFDerivAt F (Switching.Low.triangular L he).toContinuousLinearMap 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      ((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul r)
  obtain ⟨G,hG,hg⟩ := smooth_inverse (by simp [F,hz] : F 0 = 0)
    (hf.mono fun z h => contDiffAt_fst.prodMk (contDiffAt_const.mul h)) hd'
  let b := fun s => (G (s,0)).2
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ b s ∧ f (s,b s) = 0 := by
    have ht : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 (0:Pt)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hg] with s h
    have he : (G (s,0)).1 = s := congrArg Prod.fst h.2
    have hi : r * f (G (s,0)) = 0 := congrArg Prod.snd h.2
    refine ⟨(h.1.comp s (contDiffAt_id.prodMk contDiffAt_const)).snd,?_⟩
    rw [show (s,b s) = G (s,0) from Prod.ext he.symm rfl]
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hd)
  obtain ⟨η,hη,h₁⟩ := cut_at (show {s | ContDiffAt ℝ ∞ b s} ∈ 𝓝 0 from hh.mono fun _ h => h.1)
  have h₂ := hη.times (f:=b) (fun _ h => h)
  refine ⟨η*b,h₂.smooth,h₂.compact,?_,?_⟩
  · simp [b,show G (0,0) = 0 from hG]
  filter_upwards [h₁,hh] with s hs hh'
  simpa only [Pi.mul_apply,hs,one_mul] using hh'.2

end Tangential.Wall
