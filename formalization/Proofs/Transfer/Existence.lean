module
public import Proofs.Transfer.Mass

/-! Expand the cylinders after translating a crest into a fixed compact set.
The height threshold excludes the zero limit. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter Galerkin
open scoped Topology
variable {c : Cells} {T : ℝ} {W : Field}

lemma Cells.Lines.anchored (hc : c.Lines) (ht : c.LStar < T) :
    ∃ W, Variational c.upper T W ∧ 1 < W 0 := by
  obtain ⟨f,hf,_⟩ := hc.variational ht
  have hh : c.v₀ ≤ supAbs univ f := hf.cell.amplitude (fun s =>
    mul_le_mul_of_nonneg_left (hc.isUpper.minimum s) (by norm_num))
  obtain ⟨z,hz⟩ := hf.cell.approx_peak hc.isUpper (hc.v₀_gt.trans_le hh)
  exact ⟨_,hf.rotate hc z,by simpa [shift] using hz⟩

theorem Cells.Lines.expanding (hc : c.Lines) :
    ∃ T F f M, Expanding c.upper T F f M := by
  obtain ⟨R,B,hb⟩ := hc.long_bound
  let T := fun n : ℕ => (n:ℝ) + (max R c.LStar + 1)
  have ht : Tendsto T atTop atTop := tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hg (n) : max R c.LStar < T n := (lt_add_one _).trans_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  choose F hf hh using fun n => hc.anchored ((le_max_right ..).trans_lt (hg n))
  obtain ⟨φ,f,hφ,hf',hl⟩ := hc.isUpper.extract (fun n => (hf n).cell)
  have hn : f ≠ 0 := by
    intro he
    have h1 := ge_of_tendsto (hl 0) (Eventually.of_forall fun n => (hh (φ n)).le)
    rw [he,Pi.zero_apply] at h1
    exact one_pos.not_ge h1
  have hw := hc.isUpper.limit (F := F ∘ φ) (fun n => (hf (φ n)).cell) hf' hl hn
  have hu (n) : cubic (T n) (F n) ∈ Icc 0 B :=
    ⟨(hf n).pos.le,(hb _ ((le_max_left ..).trans_lt (hg n)) _ (hf n)).1⟩
  obtain ⟨M,_,ψ,hψ,hm⟩ := isCompact_Icc.tendsto_subseq (x := fun n => cubic (T (φ n)) (F (φ n)))
    (fun n => hu (φ n))
  exact ⟨T ∘ φ ∘ ψ, F ∘ φ ∘ ψ,f,M,ht.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop),
    fun n => hf _,fun x => (hl x).comp hψ.tendsto_atTop,hw,hm⟩

theorem Cells.Lines.exists_pulse (hc : c.Lines) : ∃ f, Pulse c.upper f := by
  obtain ⟨_,_,_,_,h⟩ := hc.expanding
  exact ⟨_,h.pulse hc⟩

end Tangential

