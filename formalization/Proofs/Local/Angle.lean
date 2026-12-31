module
public import Proofs.Local.Count

/-! Classical kernel correspondence and the exact angle spectrum. -/
public noncomputable section
namespace Tangential
open MeasureTheory
variable {c : Cells} {k : ℝ} {f v : Field}

lemma angular_kernel_iff (hk : 0 < k) :
    CellKernel (some (tau/k)) (c.U (stretch k f)) (stretch k v) ↔
      ContDiff ℝ 2 v ∧ Period v tau ∧ MemLp v 2 (volume.restrict (slab tau)) ∧
      ∀ x, -dx (dx v) x - k^2 * dy (dy v) x + (2*c.upper x.1-2*f x)*v x = 0 := by
  have he : k*(tau/k) = tau := mul_div_cancel₀ _ hk.ne'
  have hi : k⁻¹*tau = tau/k := by ring
  have heq (p : Pt) :
      -lap (stretch k v) p + 2 * (c.U (stretch k f)) p * stretch k v p =
      -dx (dx v) (stretchPt k p) - k^2*dy (dy v) (stretchPt k p) +
        (2*c.upper p.1-2*f (stretchPt k p))*v (stretchPt k p) := by
    simp only [Cells.U,Pi.sub_apply,liftLine,lap,dx_stretch,ddy_stretch,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,stretch_apply,show stretchPt k p = (p.1,k*p.2) from rfl]
    ring
  constructor
  · rintro ⟨hd,ha,hl,hq⟩
    have hm : L2Cell (some (tau/k)) (stretch k v) := hl
    have hs := hm.stretch (inv_pos.mpr hk) hi
    have hp := ha.2.stretch hi
    have hd' := smooth_stretch hd k⁻¹
    rw [stretch_inv hk] at hs hp hd'
    refine ⟨hd',hp,hs,fun x => ?_⟩
    have hh := hq (x.1,k⁻¹*x.2)
    rw [heq] at hh
    simpa [stretchPt,mul_inv_cancel_left₀ hk.ne'] using hh
  rintro ⟨hd,hp,hl,hq⟩
  have hm : L2Cell (some tau) v := hl
  exact ⟨smooth_stretch hd _,⟨div_pos tau_pos hk,hp.stretch he⟩,hm.stretch hk he,
    fun x => (heq x).trans (hq _)⟩

theorem IndexKernel.angle (hk : 0 < k)
    (h : IndexKernel (some (tau/k)) (c.U (stretch k f)) (stretch k f) 1) :
    AngleSpectrum c.upper f k := by
  refine ⟨angular_count hk h.1,fun v => ?_⟩
  rw [← angular_kernel_iff hk,h.2.2,dy_stretch]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a*k,stretch_injective hk ?_⟩
    rw [map_smul,mul_smul,ha]
  rintro ⟨a,rfl⟩
  exact ⟨a/k,by rw [map_smul,smul_smul,div_mul_cancel₀ _ hk.ne']⟩

end Tangential
