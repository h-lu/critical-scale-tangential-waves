module
public import Proofs.Local.Plane

/-! Recovery of all classical square-integrable kernel vectors and
the variational count on the physical cylinder. -/
public noncomputable section
namespace Tangential
variable {c : Cells} {T : ℝ} {U W f g : Field} {t : Option ℝ}

lemma Cells.Lines.kernel_core (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hp : Period W T) (hv : CellKernel (some T) (c.U W) f) : Core T f := by
  refine forced_core hc.isUpper (hw.core hc.isUpper hp) (Core.zero T) hv.1 hv.2.1.2
    (hc.kernel_bounded hw hv) ?_
  intro x
  simp only [Pi.zero_apply,sub_zero]
  simpa only [U,Pi.sub_apply,liftLine] using (neg_add_eq_zero.mp (hv.2.2.2 x))

lemma Cells.Lines.kernel_mode (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hp : Period W T) (hv : CellKernel (some T) (c.U W) f) :
    StrongMode (some T) (c.U W) 0 f := by
  have hf := hc.kernel_core hw hp hv
  exact ⟨hv.1,hf.form hv.2.1.1,hf.first.first.l2,hf.second.second.l2,
    fun x => by rw [zero_mul]; exact hv.2.2.2 x⟩

lemma LowModes.simple (h : LowModes t U f)
    (hn : ∃ v, Negative t U v) (hg : StrongMode t U 0 g) : ∃ a : ℝ, g = a • f := by
  obtain ⟨v,hv,_,hq⟩ := hn
  rw [zero_mul] at hq
  have h0 := hg.energy_left hg.form
  rw [energy_self,zero_mul] at h0
  have he (a b : ℝ) : cellQ t U (a • jet g + b • v) = b^2 * cellQ t U v := by
    rw [cellQ_linear h.matched hg.form (hv.smul _),h0,hg.energy_left (hv.smul _),cellQ_smul]
    ring
  obtain ⟨a,b,d,hab,hq',hm⟩ := h.plane hg.form hv
    (fun a b => by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le)
  rw [he] at hq'
  have hb := sq_eq_zero_iff.mp ((mul_eq_zero.mp hq').resolve_right hq.ne)
  have ha := hab.resolve_right (not_not.mpr hb)
  rw [hb,zero_smul,add_zero] at hm
  have hz : d • f + a • g = 0 := ((h.mode.form.smul d).add (hg.form.smul a)).eq_zero_of_mass
    ((h.mode.smooth.continuous.const_smul d).add (hg.smooth.continuous.const_smul a)) hm
  exact ⟨a⁻¹*(-d),by rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right hz,inv_smul_smul₀ ha]⟩

lemma LowModes.spectrum (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ha : Allowed (some T) W) (h : LowModes (some T) (c.U W) (dy W)) :
    IndexKernel (some T) (c.U W) W 1 := by
  refine ⟨⟨hw.direction hc ha,h.index⟩,h.nonzero,fun v => ⟨fun hv =>
    h.simple (hw.instability hc.isUpper ha) (hc.kernel_mode hw ha.2 hv),?_⟩⟩
  rintro ⟨a,rfl⟩
  exact (hw.dy_kernel hc.isUpper ha (show FiniteEnds (some T) W from ha.1)).smul a

end Tangential
