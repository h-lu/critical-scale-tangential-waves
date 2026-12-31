module
public import Proofs.Nodal.Weak

/-! Two disjoint nodal pieces of the translation derivative cannot
both be nonzero while omitting the same open transverse interval. -/
public noncomputable section
namespace Tangential.Nodal
open Set MeasureTheory Filter
open scoped Topology
variable {f W U : Field} {S D : Set Pt} {T a : ℝ} {c : Cells}

lemma part_zero (h : StrongMode (some T) U 0 f)
    (hv : CellForm (some T) (part S f)) : cellQ (some T) U (part S f) = 0 := by
  have he := h.weak hv
  rw [zero_mul] at he
  rw [← energy_self]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [part,cross,jet,hx]

lemma disjoint (h : Disjoint S D) (T : ℝ) (U f : Field) :
    energy (some T) U (part S f) (part D f) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : x ∈ S
  · simp [part,cross,disjoint_left.mp h hx]
  simp [part,cross,hx]

lemma exclude (hc : c.Lines) (hr : c.RankBounds) (hw : Variational c.upper T W)
    (hm : StrongMode (some T) (c.U W) 0 f)
    (hS : Side S f) (hD : Side D f) (hs : repeats S T) (hd : repeats D T)
    (he : Disjoint S D) (hg : ∀ᶠ z in 𝓝 a, ∀ s, (s,z) ∉ S ∪ D)
    (hx : S.Nonempty) (hy : D.Nonempty) : False := by
  let u := part S f
  let v := part D f
  have hu : CellForm (some T) u := hS.form hs hm.form
  have hv : CellForm (some T) v := hD.form hd hm.form
  have hq : cellQ (some T) (c.U W) u = 0 := part_zero hm hu
  have hq' : cellQ (some T) (c.U W) v = 0 := part_zero hm hv
  have hp : Matched (c.U W) := (hc.matched_iff _).mpr (.inr hw.cell)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have hn : pair (some T) u.1 (W*W) ≠ 0 := by
    intro hn
    have hk := hw.equality hc hu hS.continuous hq hn
    have hz : u.1 = 0 := by
      apply hc.kernel_zero hr hw.cell hk (a := a)
      filter_upwards [hg] with z hz
      exact fun s => indicator_of_notMem (fun h => hz s (.inl h)) _
    exact hS.interior x hx ((indicator_of_mem hx f).symm.trans (congrFun hz x))
  let r := -pair (some T) v.1 (W*W) / pair (some T) u.1 (W*W)
  have h0 : cellQ (some T) (c.U W) (r • u + v) = 0 := by
    rw [cellQ_linear hp hu hv,hq,hq',show energy (some T) (c.U W) u v = 0 from disjoint he ..]
    ring
  have h1 : pair (some T) (r • u + v).1 (W*W) = 0 := by
    change pair _ (r • u.1 + v.1) _ = _
    rw [pair_add (hu.l2.const_smul r) hv.l2 (hw.norms hc).2,pair_smul,
      show r * _ = _ from div_mul_cancel₀ _ hn,neg_add_cancel]
  have hk := hw.equality hc ((hu.smul r).add hv) ((hS.continuous.const_smul r).add hD.continuous) h0 h1
  have hz : (r • u + v).1 = 0 := by
    apply hc.kernel_zero hr hw.cell hk (a := a)
    filter_upwards [hg] with z hz
    intro s
    have hl : (s,z) ∉ S := fun h => hz s (.inl h)
    have hr : (s,z) ∉ D := fun h => hz s (.inr h)
    simp [u,v,part,hl,hr]
  have hl : y ∉ S := disjoint_left.mp he.symm hy
  exact hD.interior y hy (by simpa [u,v,part,hl,hy] using congrFun hz y)

end Tangential.Nodal

