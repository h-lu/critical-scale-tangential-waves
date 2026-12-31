module
public import Proofs.ModeWeight.Rate

/-! Stress of the selected profiles, including a sequence that visits the zero cell. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeLimit SectionJets SectionSample SmoothLimit ModePeak

variable {c : Cells} {g : Geometry} {σ τ : Line} {A : ℝ → Field}
  {h y z a t L η : ℝ} {H Y D : Steps} {N : ℕ → ℕ}
  {F U : Solutions} {f r W R : Field}

lemma profile_limit (hc : c.Planar) (hn : Tendsto N atTop atTop) (h : Across U W)
    (hu : Matched (c.U W)) : Points (fun n => frozen hc (N n) (U n)) W := by
  have hw : Continuous W := by
    rcases (hc.1.matched_iff _).mp hu with rfl|hw
    · exact continuous_const
    exact hw.1.1.continuous
  intro p
  apply (h id tendsto_id |>.point p).congr_dist
  apply tendsto_order.mpr
  refine ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le dist_nonneg,fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := exists_nat_gt ‖p‖
  let i := max k m
  filter_upwards [h.close hw i,hn.eventually (eventually_ge_atTop i)] with n ht hi
  have he := (best hc (N n) (U n)).best i hi ⟨W,hu,ht⟩
  have hm' : ‖p‖ ≤ (i:ℝ) := hm.le.trans (Nat.cast_le.mpr (le_max_right ..))
  have hk' : (k:ℝ) ≤ i := Nat.cast_le.mpr (le_max_left ..)
  rw [Real.dist_eq]
  exact (he p hm').trans_lt ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left hk' _)).trans_lt hk)

lemma stress (hc : c.Lines) (hF : ∀ n, Matched (c.U (F n)))
    (hw : Matched (c.U W)) (hl : Points F W) :
    Tendsto (fun n => c.stress (F n) 0) atTop (𝓝 (c.stress W 0)) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  by_cases h0 : ∃ᶠ n in atTop, F (φ n) = 0
  · obtain ⟨a,ha,he⟩ := frequently_iff_seq_forall.mp h0
    have heq : W = 0 := funext fun p => tendsto_nhds_unique ((hl p).comp (hφ.comp ha))
      (tendsto_const_nhds.congr fun n => (congrFun (he n) p).symm)
    refine ⟨a,?_⟩
    simp only [Function.comp_def,he,heq]
    exact tendsto_const_nhds
  obtain ⟨m,hm⟩ := eventually_atTop.mp (not_frequently.mp h0)
  let a := fun i => m+i
  have ha : StrictMono a := fun _ _ hi => Nat.add_lt_add_left hi m
  have hk (n) := ((hc.matched_iff _).mp (hF (φ (a n)))).resolve_left (hm _ (Nat.le_add_right ..))
  exact ⟨a,stress_limit hc hk ((hc.matched_iff _).mp hw) (hl.subseq (hφ.comp ha.tendsto_atTop))⟩

def density (hc : c.Planar) (g : Geometry) (σ : Line) (A : ℝ → Field) (n : ℕ)
    (h : ℝ) (u : Field) (y : ℝ) :=
  g.b c y * σ (c.stress (frozen hc n (g.Scaled A h u y)) 0)

lemma density_limit (hc : c.Planar) (hσ : Rate c σ) (hg : g.Admissible)
    (hn : Tendsto N atTop atTop) (hy : Tendsto Y atTop (𝓝 y))
    (h : Across (seen g A H Y U) W) (hw : Matched (c.U W)) :
    Tendsto (fun n => density hc g σ A (N n) (H n) (U n) (Y n))
      atTop (𝓝 (g.b c y * σ (c.stress W 0))) := by
  have hm (n) := (best hc (N n) (seen g A H Y U n)).chosen.matched hc.1
  have ht := stress hc.1 hm hw (profile_limit hc hn h hw)
  have hu := (hσ.cont _ (range hc hw)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => range hc (hm n)⟩)
  exact (((hg.third_cont.tendsto _).comp hy).const_mul _).mul hu

end Tangential.ModeWeight
