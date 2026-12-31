module
public import Proofs.Repeat.Partition

/-! Transfer the block inequality to all weak jets. Only mass
convergence is used. The positive part of the quadratic form is
bounded above by its value before projection. -/
public noncomputable section
namespace Tangential.Repeat
open Set MeasureTheory Filter Galerkin
open scoped Topology
variable {c : Cells} {T L : ℝ} {d : ℕ} {W f : Field} {v : Jet}

lemma proj_core (b : Frame c T) (s : Finset Index) (f : Field) :
    Core T (b.proj s f) := by
  rw [Frame.proj,Frame.synth_eq]
  exact (coreSpace T).sum_mem (fun i _ => (b.core i).smul _)

lemma potential_limit {F : ℕ → Field} (hw : PositiveCell c.upper W)
    (h : InMass (some T) F f) :
    Tendsto (fun n => tri T (F n) (F n) W) atTop (𝓝 (tri T f f W)) := by
  obtain ⟨C,hC⟩ := hw.2.1
  have hh : InMass (some T) (fun n => W * F n) (W*f) :=
    h.mul_bounded (G:=fun _ => W) (C:=C) (fun _ => hw.1.1.continuous)
      (fun _ x => hC x trivial) (Metric.tendstoUniformly_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ => by simpa using hε)
  simp_rw [tri_swap T _ _ W]
  exact hh.pair h

lemma weak_bound (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (ht : T = d*(L/2)) (hp : Period W T) (hv : CellForm (some T) v) :
    0 ≤ cubic L W * cellQ (some T) (c.U W) v +
      2 * ∑ i : Fin d, pair (some T) v.1 (test L W i) ^ 2 := by
  obtain ⟨b⟩ := frame hc hv.2.2.1
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Index)
  have hm := b.project_limit hs hv.l2
  have hi := potential_limit hw.cell hm
  have hW := hw.cell.core hc.isUpper hp
  have hh := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ =>
    (hm.pair (InMass.const (test_l2 hW L i))).pow 2)
  rw [shift_form hc hw.cell hv]
  apply ge_of_tendsto' (((tendsto_const_nhds.sub (hi.const_mul 2)).const_mul _).add
    (hh.const_mul 2))
  intro n
  have hk := proj_core b (s n) v.1
  have h := core_bound hc hw he hk ht b.pos
  rw [shift_form hc hw.cell (hk.form b.pos)] at h
  exact h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (sub_le_sub (b.proj_energy (s n) hv) le_rfl) hw.pos.le) _)

lemma nonnegative (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (ht : T = d*(L/2)) (hp : Period W T) (hv : CellForm (some T) v)
    (ho : ∀ i : Fin d, pair (some T) v.1 (test L W i) = 0) :
    0 ≤ cellQ (some T) (c.U W) v := by
  have hh := weak_bound hc hw he ht hp hv
  simp only [ho,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,add_zero] at hh
  exact nonneg_of_mul_nonneg_right hh hw.pos

end Tangential.Repeat
