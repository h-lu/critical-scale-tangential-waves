module
public import Proofs.Continuation.Valley

/-! A positive limit centered at a minimum cannot be a pulse.
No bounds on the varying periods are needed in this argument. -/
public noncomputable section
namespace Tangential
open Filter Set MeasureTheory
open scoped Topology
variable {c : Cells} {W : Field} {T u : ℝ}

lemma Valley.minimum (h : Valley c W T) (hc : c.Lines) (z : ℝ) :
    c.signal W 0 ≤ c.signal W z := by
  have hh := ((h.cycle hc).bounds hc (z-T/2)).1
  have he := h.least.2.1.signal hc 0
  rw [zero_add] at he
  rwa [hc.signal_shift,hc.signal_shift,add_halves,sub_add_cancel,he] at hh

namespace Cells.Lines
variable (hc : c.Lines)
include hc

lemma minimum_periodic (hw : PositiveCell c.upper W)
    (hm : ∀ z, c.signal W 0 ≤ c.signal W z) : ∃ T, 0 < T ∧ Period W T := by
  by_contra! hn
  have ha : Aperiodic W := hn
  obtain ⟨φ,f,hφ,hf,hl⟩ := hc.isUpper.extract (F:=fun n : ℕ => shift W n) (fun n => hw.shift _)
  have he := ha.translated_limit hc hw (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) hf hl
  obtain ⟨B,hB⟩ := hw.2.1
  have ht := hc.signal_limit (F:=fun n => shift W (φ n))
      (fun n => (hw.shift _).1.1.continuous) (B:=B) (fun n _ => hB _ trivial) hl 0
  rw [he,signal_zero] at ht
  exact (hc.signal_pos hw.1.1.continuous hw.2.1 (a:=0) fun _ => hw.2.2 _).not_ge
    (ge_of_tendsto' ht (fun n => by rw [hc.signal_shift]; exact hm _))

lemma minimum_valley (hw : PositiveCell c.upper W) (he : EvenZ W)
    (hm : ∀ z, c.signal W 0 ≤ c.signal W z) (hn : c.signal W 0 ≠ c.lineValue) :
    ∃ T, Valley c W T := by
  have hv : Varies W := by
    by_contra hv
    exact hn (by rw [hc.line_of_constant hw hv]; rfl)
  obtain ⟨t,ht,hp⟩ := hc.minimum_periodic hw hm
  obtain ⟨T,hl⟩ := hw.least_of_period hc.isUpper hv ht hp
  have hT := half_pos hl.1
  refine ⟨T,⟨⟨hw,hl,he⟩,(hm _).lt_of_ne fun h => ?_⟩⟩
  exact hT.ne (hl.signal_inj hc hw he ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ h)

lemma troughs_boundary (hu : u ∈ closure c.troughs) (h0 : u ≠ 0) (hl : u ≠ c.lineValue) :
    u ∈ c.troughs := by
  obtain ⟨a,ha,hu⟩ := mem_closure_iff_seq_limit.mp hu
  choose F t hF ha' using (show ∀ n, ∃ W T, Valley c W T ∧ c.signal W 0 = a n from ha)
  obtain ⟨φ,f,hφ,hf,h⟩ := hc.isUpper.extract (F:=F) (fun n => (hF n).cell)
  obtain ⟨B,_,hb⟩ := hc.isUpper.amplitude_cap
  have hs (z : ℝ) := hc.signal_limit (F:=fun n => F (φ n)) (fun n => (hF _).cell.1.1.continuous)
    (B:=B) (fun n x => ((hF _).cell.2.1.le_sup x).trans (hb _ (hF _).cell)) h z
  have he : c.signal f 0 = u := by
    have h1 := hs 0
    simp_rw [ha'] at h1
    exact tendsto_nhds_unique h1 (hu.comp hφ.tendsto_atTop)
  have hn : f ≠ 0 := fun e => h0 (by rw [← he,e,signal_zero])
  have hp := hc.isUpper.limit (F:=fun n => F (φ n)) (fun n => (hF _).cell) hf h hn
  have hev : EvenZ f := by
    intro s z
    have h1 := h (s,-z)
    simp_rw [fun n => (hF n).even s z] at h1
    exact tendsto_nhds_unique h1 (h (s,z))
  have hm (z : ℝ) : c.signal f 0 ≤ c.signal f z :=
    le_of_tendsto_of_tendsto' (hs 0) (hs z) (fun n => (hF _).minimum hc z)
  obtain ⟨T,hT⟩ := hc.minimum_valley hp hev hm (by rwa [he])
  exact ⟨f,T,hT,he⟩

lemma troughs_bdd : BddAbove c.troughs := by
  obtain ⟨B,_,hb⟩ := hc.isUpper.amplitude_cap
  refine ⟨(∫ s, |c.weight s|)*B,?_⟩
  rintro u ⟨W,T,h,rfl⟩
  exact (le_abs_self _).trans (hc.signal_bound _ (fun x _ =>
    (h.cell.2.1.le_sup x).trans (hb _ h.cell)) _)

end Cells.Lines
end Tangential
