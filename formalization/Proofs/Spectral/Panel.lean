module
public import Proofs.Spectral.Positive

/-! Apply the finite check at the midpoint of a cubic trial. -/
public noncomputable section
namespace Tangential.Spectral
open Certificate

lemma midpoint (v : Panel) : center v.grid (v.u[0]?.getD []) = v.W unit 0 := by
  ext p
  simp [center,Panel.W,poly,Finset.sum_range_succ,Grid.coeff,Grid.row]

theorem panel {p : Plan} {v : Panel} {d j a : ℝ} (h : v.Legal d j a)
    (hr : p.Ready) (ht : p.inputs v.grid (v.u[0]?.getD []) = true)
    (he : p.lo = v.lo) (ha : p.shift = a) : Rect.Test v a := by
  have hz : Shape v.grid (v.u[0]?.getD []) := ⟨h.shape.1,h.shape.2 0⟩
  have hs : Rect.floor p.shift (Rect.profile (center v.grid (v.u[0]?.getD []))) := by
    rw [midpoint,ha]
    exact Rect.profile_floor h.cap (h.estimate (by norm_num))
  have hm := Plan.certify hr ht hz hs
  rw [midpoint,ha,Plan.freq,he] at hm
  exact ⟨_,_,_,hm⟩

end Tangential.Spectral
