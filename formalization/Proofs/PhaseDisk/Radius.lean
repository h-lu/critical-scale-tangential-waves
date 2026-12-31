module
public import Proofs.PhaseDisk.Lift

/-! Analytic conversion from the physical action radius to the graph mode coordinate. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma factor {u : Line} {d : ℝ} (ha : AnalyticAt ℝ u 0) (hu : u 0 = 0)
    (hd : HasDerivAt u d 0) (hp : 0 < d) :
    ∃ a : Line, AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧
      ∀ᶠ j in 𝓝[≥] (0:ℝ), √(u j) = a j * √(2*j) := by
  obtain ⟨r,hr,he⟩ := analytic_first ha
  simp only [hu,zero_add,smul_eq_mul] at he
  have h0 : 0 < r 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).fun_mul hr.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    simpa using hp.trans_eq (hd.unique hh)
  have ht : AnalyticAt ℝ (fun j => r j/2) 0 := hr.div_const
  have hh := half_pos h0
  refine ⟨fun j => √(r j/2),(analytic_pos_sqrt hh).comp (f:=fun j => r j/2) (x:=0) ht,sqrt_pos.mpr hh,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hr.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with j hj hp'
  rw [hj,← sqrt_mul (half_pos hp').le,show r j/2*(2*j) = j*r j by ring]

include h in
theorem radial :
    ∃ (g : ℝ → H c.LStar) (a : Line), b.Branch g ∧ AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧
      ∀ᶠ j in 𝓝[≥] (0:ℝ),
        center b j = b.wavePoint g (a j * √(2*j)) := by
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := h.lines.cubic_bound
  obtain ⟨d,hf⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hβ⟩ := hf.parameter
  have hk := h.localLaw
  have ht : AnalyticAt ℝ β (c.k 0) := by rw [hk.value]; exact hβ.analytic
  have hd := hβ.slope
  rw [← hk.value] at hd
  have hv : β (c.k 0) = 0 := by rw [hk.value,hβ.zero]
  have hs := mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos zero_lt_two h.lines.kStar_pos)) hf.pos) hk.slope
  rw [← hk.value] at hs
  obtain ⟨r,hr,hpos,he⟩ := factor (ht.comp hk.analytic) hv
    (hd.comp 0 hk.analytic.differentiableAt.hasDerivAt) hs
  refine ⟨g,fun j => c.normalizer * r j,hg,analyticAt_const.mul hr,
    mul_pos h.lines.normalizer_pos hpos,?_⟩
  rw [← insert_Ioi,nhdsWithin_insert,eventually_sup]
  constructor
  · rw [eventually_pure,center_zero]; simp [Frame.wavePoint]
  filter_upwards [he.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self),
    Ioo_mem_nhdsGT h.maximum_pos,
    hk.limit.eventually (hg.physical_family hf h.lines.rank_bounds hβ)] with j he' hj hw
  have hw' := (h.planar.waves.2.1 _ _ hw.1).2
  apply b.angles_inj
  rw [centered b h (Ioo_subset_Ico_self hj),ActionData.angular hj,← hw',stretch_inv (h.k_pos hj)]
  change b.angles (b.wavePoint g (c.normalizer * √((β ∘ c.k) j))) = _
  rw [he',mul_assoc]

end Tangential.PhaseDisk
