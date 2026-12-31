module
public import Proofs.CylStart.Dilation

/-! Transport of the actual translation kernel and full count to the straight long cylinder. -/
@[expose] public noncomputable section
namespace Tangential.CylStart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear WholeGap

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V U W f u : Field} {T L : ℝ} {v : Jet}


lemma kernel (hr : 0 < r) (he : r*L = T) (hf : CellKernel (some T) U f) (hn : f ≠ 0) :
    CylForm.mode L 1 (potential r U) 0 (dilate f r) := by
  obtain ⟨hc,ha,hm,hq⟩ := hf
  refine ⟨fun hz => hn ?_,per he ha.2,smooth_dilate hc r,?_,fun x => ?_⟩
  · have hh := (dilate_back (inv_pos.mpr hr) f).symm
    rw [inv_inv,hz] at hh
    exact hh
  · rw [← preimage hr he]
    apply (show MeasurableEmbedding (scale r) from (home hr).measurableEmbedding).memLp_map_measure_iff.mp
    rw [scaled_measure hr (slab_meas _)]
    exact hm.smul_measure ENNReal.ofReal_ne_top
  · have hh := congrFun (lap_dilate hc r) x
    simp only [lap,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    simp only [one_mul,Pi.one_apply,div_one,zero_mul,potential]
    have hj := hq (scale r x)
    change -dx (dx (dilate f r)) x - dy (dy (dilate f r)) x +
      r^2*(2*U (scale r x))*f (scale r x) = 0
    change dx (dx (dilate f r)) x + dy (dy (dilate f r)) x =
      r^2 * lap f (scale r x) at hh
    linear_combination -hh + r^2 * hj

def Start (T : ℝ) (M V : Field) (n : ℕ) :=
  Count ℝ (Below (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V) 0) (2*n-1) ∧
    ∃ v, CylForm.mode T M V 0 v

lemma straight (hc : c.Planar) (hr : 0 < r) (hl : 0 < L)
    (ht : r*L = n*T) (hn : 1 ≤ n) (hT : c.LStar < T) (δ : ℝ) :
    Start L 1 (potential r (c.U (shift (c.W T) δ))) n := by
  have h : 0 < r*L := mul_pos hr hl
  have he : r*L/n = T := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [ht,mul_div_cancel_left₀ _ hp.ne']
  have hu := (hc.2.2.2.2.2.2.1 (r*L) h).2 n hn
    ((hc.1.repeat_range hn).mpr (he.symm ▸ hT)) (shift (c.W T) δ) ⟨δ,by rw [he]⟩
  obtain ⟨_,hcount,hne,hker⟩ := hu
  exact ⟨count hr rfl hcount,_,kernel hr rfl ((hker (dy _)).mpr ⟨1,(one_smul ℝ _).symm⟩) hne⟩

end Tangential.CylStart
