module
public import Proofs.Automatic.Sliding

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {U W V : Field} {r ε k : ℝ}

def lin (ε : ℝ) (V f : Field) (x : Pt) := -(ε^2)*lap f x - V x*f x

/-- A strictly positive supersolution permits comparison on a disk without
a sign assumption on the zeroth-order coefficient. -/
theorem ratio_bound (hk : 0 < k)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hp : ∀ z, rad2 0 z ≤ r^2 → 0 < W z)
    (hw : ∀ z, rad2 0 z ≤ r^2 → 0 < lin ε V W z)
    (hb : ∀ z, rad2 0 z = r^2 → U z = 0)
    (he : ∀ z, rad2 0 z ≤ r^2 → lin ε V U z ≤ k * lin ε V W z) :
    U 0 ≤ k * W 0 := by
  let S := {z | rad2 0 z ≤ r^2}
  have hz : (0:Pt) ∈ S := by simp [S,sq_nonneg]
  have hc : ContinuousOn (U/W) S := hU.continuous.continuousOn.div
    hW.continuous.continuousOn (fun z h => (hp z h).ne')
  obtain ⟨x,hx,hm⟩ := (compact_rad2 0 (r^2)).exists_isMaxOn ⟨0,hz⟩ hc
  let a := U x / W x
  have ha : U x = a*W x := (div_mul_cancel₀ _ (hp x hx).ne').symm
  have h (z) (h : z ∈ S) : U z ≤ a * W z := (div_le_iff₀ (hp z h)).mp (hm h)
  by_contra! hn
  have hka : k < a := (mul_lt_mul_iff_left₀ (hp 0 hz)).mp (hn.trans_le (h _ hz))
  have hi : rad2 0 x < r^2 := lt_of_le_of_ne hx (by
    intro hh
    exact (mul_pos (hk.trans hka) (hp x hx)).ne ((hb x hh).symm.trans ha))
  have hm' : IsLocalMax (U-a • W) x := by
    filter_upwards [(smooth_rad2 0).continuous.continuousAt (ge_mem_nhds hi)] with z hz'
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [ha,h z hz']
  have hd : ContDiff ℝ 2 (a • W) := hW.const_smul a
  have hl : lap (U-a • W) x ≤ 0 := lap_nonpos (hU.sub hd).continuous.continuousAt hm'
  rw [lap_sub hU.contDiffAt hd.contDiffAt,lap_smul,Pi.smul_apply,smul_eq_mul] at hl
  have hl' := (he _ hx).trans_lt (mul_lt_mul_of_pos_right hka (hw _ hx))
  unfold lin at hl'
  rw [ha] at hl'
  linarith only [hl',mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hl]

end Tangential.Wall.Automatic
