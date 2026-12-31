module
public import Proofs.Planar.Unique

/-! Two section coordinates determine a slowly growing Jacobi field.
On a reflection axis the translation spans the kernel of the first
coordinate. The other direction has linear drift. -/
public noncomputable section
namespace Tangential
open Data Set Filter
variable {c : Cells} {T a : ℝ} {W v w : Field}

lemma Cells.Lines.slow_data_sub (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hv : SlowJacobi (c.U W) v) (hw' : SlowJacobi (c.U W) w) (a : ℝ) :
    sectionData (c.normalized (v-a • w)) 0 =
      sectionData (c.normalized v) 0 - a • sectionData (c.normalized w) 0 := by
  have hW := hc.normalized hw
  have hν : (0:ℝ) < 1 := one_pos
  rw [normalized_sub,observe_sub ((hc.slow_field hv hν).higher hc hW hW hν.le 1)
    ((hc.slow_field (hw'.smul a) hν).higher hc hW hW hν.le 1)]
  simp only [data_eq,normalized_smul,dy_smul,observe_smul]
  rfl

lemma AxisOrbit.zero_signal (h : AxisOrbit c W T) (hc : c.Lines)
    (hv : SlowJacobi (c.U W) v) (hs : observe (c.normalized v) 0 = 0) :
    ∃ a : ℝ, v = a • dy W := by
  have hd := h.cell.1.1.differentiable (by decide)
  have hw := h.translation hc
  have hz := h.even.dy_zero hd
  have hn : observe (dy (c.normalized (dy W))) 0 ≠ 0 :=
    fun e => h.least.varies.dy_ne hd (hc.slow_zero h.cell hw hz e)
  let a := observe (dy (c.normalized v)) 0 / observe (dy (c.normalized (dy W))) 0
  refine ⟨a,sub_eq_zero.mp (hc.slow_unique h.cell (hv.sub (hw.smul a)) ?_)⟩
  rw [hc.slow_data_sub h.cell hv hw,data_eq,data_eq,Prod.mk_eq_zero]
  · exact ⟨by simp [hs,show observe (c.normalized (dy W)) 0 = 0 by
        simp [observe,dot,row,Cells.normalized,hz]],
      by simp [a,div_mul_cancel₀ _ hn]⟩

lemma AxisOrbit.span (h : AxisOrbit c W T) (hc : c.Lines)
    (hw : SlowJacobi (c.U W) w) (hs : c.signal w 0 = 1)
    (hv : SlowJacobi (c.U W) v) :
    ∃ a b : ℝ, v = b • dy W + a • w := by
  rw [Cells.signal,zero_mul,average_eq] at hs
  have hn := right_ne_zero_of_mul_eq_one hs
  let a := observe (c.normalized v) 0 / observe (c.normalized w) 0
  have he := congrArg Prod.fst (hc.slow_data_sub h.cell hv hw a)
  obtain ⟨b,hb⟩ := h.zero_signal hc (hv.sub (hw.smul a)) (by
    simpa [data_eq,a,div_mul_cancel₀ _ hn] using he)
  exact ⟨a,b,sub_eq_iff_eq_add.mp hb⟩

lemma BoundedField.scalar (h : BoundedField v) (a : ℝ) : BoundedField (a • v) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨|a| * B,fun x hx => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)

lemma BoundedField.drift (h : BoundedField (a • zMul v)) (hp : Period v T)
    (ht : 0 < T) (hn : v ≠ 0) : a = 0 := by
  obtain ⟨B,hB⟩ := h
  by_contra ha
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change v x ≠ 0 at hx
  have hc := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hx)
  obtain ⟨n,hn⟩ := exists_nat_gt ((B / (|a| * |v x|) - x.2)/T)
  have hu := (div_lt_iff₀ hc).mp (sub_lt_iff_lt_add'.mp ((div_lt_iff₀ ht).mp hn))
  have hh := hB (x.1,x.2+n*T) trivial
  have hv : v (x.1,x.2+n*T) = v x := by
    simpa only [shift,zsmul_eq_mul,Int.cast_natCast] using congrFun (hp.smul_int n) x
  simp only [Pi.smul_apply,zMul,Pi.mul_apply,smul_eq_mul,hv,abs_mul] at hh
  apply hu.not_ge
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)).trans hh

end Tangential
