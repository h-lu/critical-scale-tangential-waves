module
public import Proofs.Radial.Rotation

/-! Boundary traces of all radial iterates on the crest. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff
variable {V : Line} {W f : Field} {S : Set ℝ}

lemma right_deriv_nonneg {g : Line} {v : ℝ} (h : HasDerivAt g v 0)
    (h0 : g 0 = 0) (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ g t) : 0 ≤ v := by
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,hp] with t ht ht'
  rw [slope_def_field,h0,sub_zero,sub_zero]
  exact div_nonneg ht' (mem_Ioi.mp ht).le

lemma HalfStrip.trace (hs : HalfStrip W S) (h : Axial f)
    (h0 : ∀ s, f (s,0) = 0)
    (hh : ∀ n : ℕ, ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ radial^[n] f x) :
    CompletelyMonotone (fun s => dy f (s,0)) := by
  intro n s hss
  rw [← radial_section,h.iter_dy]
  refine right_deriv_nonneg (slice_y (h.iter n).diff (s,0)) (radial_vanish h0 n s) ?_
  obtain ⟨d,hd,hd'⟩ := hs.start
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht ht'
  exact hh n (s,t) hss (hd' ⟨(mem_Ioi.mp ht).le,(mem_Iio.mp ht').le⟩)

lemma dy_neg (f : Field) : dy (-f) = -dy f := funext fun _ => deriv.neg

namespace WaveOrPulse
variable (h : WaveOrPulse V W) (hV : IsUpper V)
include h hV

theorem crest_complete : CompletelyMonotone (crest W) := h.positive.complete hV 0

theorem curvature_complete : CompletelyMonotone (crestK W) := by
  obtain ⟨S,hs⟩ := h.strip hV
  have ha := h.positive.axial hV
  have h0 (s : ℝ) : (-dy W) (s,0) = 0 := by
    rw [Pi.neg_apply,(h.even hV).dy_zero ha.diff s,neg_zero]
  have he := hs.trace ha.dy.neg h0 (Radial.velocity h.positive hV hs)
  rw [dy_neg] at he
  exact he

theorem rotation_complete : CompletelyMonotone (Gamma (crest W) - crestK W) := by
  obtain ⟨S,hs⟩ := h.strip hV
  have ha := h.positive.axial hV
  have h0 (s : ℝ) : Radial.rot W (s,0) = 0 := by
    simp [Radial.rot,(h.even hV).dy_zero ha.diff s]
  have he := hs.trace (Radial.rot_reg ha) h0 (Radial.rotation h.positive hV hs)
  have eq : (fun s => dy (Radial.rot W) (s,0)) = Gamma (crest W) - crestK W := by
    rw [Radial.rot,dy_sub (Radial.second.mul ha.next).diff ha.dy.neg.diff,
      dy_mul Radial.second.diff ha.next.diff,Radial.second_y,dy_neg]
    ext s
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,one_mul,zero_mul,add_zero]
    rfl
  rwa [eq] at he

end WaveOrPulse
end Tangential

