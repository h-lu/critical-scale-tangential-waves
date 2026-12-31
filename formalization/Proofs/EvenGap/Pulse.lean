module
public import Proofs.EvenGap.Moments

/-! Passage to the half-line estimate at the pulse with the same constant as for the long waves. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


variable {c : Cells} {d ε : ℝ}

/-- The stress bound is taken strictly positive so that long waves are included. -/
lemma pulse (hc : c.Planar) (he : ε < c.HStar)
    (hw : ∀ {W l}, Wave c.upper W (2*l) → c.stress W 0 ≤ c.HStar-ε → Estimate (slab l) c W d) :
    Estimate H c c.Q d := by
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  have hm : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 c.HStar ∧ r ≤ c.HStar-ε := by
    filter_upwards [Ioo_mem_nhdsGT hc.1.hStar_pos, Ioo_mem_nhdsGT (sub_pos.mpr he)]
      with _ h1 h2 using ⟨h1,h2.2.le⟩
  obtain ⟨r,hr,hs⟩ := frequently_iff_seq_forall.mp hm.frequently
  let l := fun n => c.lengthH F P (r n) / 2
  let W := fun n => c.centerH F P (r n)
  have hl : Tendsto l atTop atTop := (h.length_zero.comp hr).atTop_div_const zero_lt_two
  have hW (n) : Wave c.upper (W n) (2*l n) := by
    unfold l
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact (h.waveH (hs n).1).1
  have hf := hc.1.long_wave hc.2.2.2.1 hW (hl.const_mul_atTop zero_lt_two)
  intro v hv
  have hu := mass_limit hl hv
  have hq := cost_limit hc.1 hl hv (fun n => (hW n).1) hf
  obtain ⟨hm,hb⟩ := moments hc hl hW hf hv
  apply le_of_tendsto_of_tendsto' (((hu.const_mul d).sub hq).mul hm) ((hb.pow 2).const_mul 2)
  intro n
  exact hw (hW n) ((h.waveH (hs n).1).2.trans_le (hs n).2) v
    (restrict_test open_H (Ends.slab_o _) (sub_H _) hv)

theorem estimates (hc : c.Planar) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Estimate H c c.Q d ∧
      ∀ {W l}, Wave c.upper W (2*l) → c.stress W 0 ≤ c.HStar-ε → Estimate (slab l) c W d := by
  let e := min ε (c.HStar/2)
  have he : 0 < e := lt_min hε (half_pos hc.1.hStar_pos)
  have he' : e < c.HStar := (min_le_right _ _).trans_lt (half_lt_self hc.1.hStar_pos)
  obtain ⟨δ,hδ,h⟩ := uniform c hc he
  let b := min δ (c.μ^2/2)
  have hb : 0 < b := lt_min hδ (half_pos (sq_pos_of_pos hc.1.mu_pos))
  have h' {W l} (hw : Wave c.upper W (2*l)) (hs : c.stress W 0 ≤ c.HStar-e) :
      Estimate (slab l) c W (b/2) :=
    half (Ends.facts hc hw) (fun {_} ha ha' => h hw hs ha (ha'.trans_le (min_le_left ..)))
      hb (min_le_right ..)
  exact ⟨_,half_pos hb,pulse hc he' h',fun {_ _} hw hs => h' hw
    (hs.trans (sub_le_sub_left (min_le_left ..) _))⟩

end Tangential.EvenGap

