module
public import Proofs.Long.Weak

/-! At the pulse the positive potential on a tail makes the scalar
observation injective already among bounded solutions of the Jacobi
equation. This avoids an integrability hypothesis on the limit. -/
public noncomputable section
namespace Tangential
open Data
variable {c : Cells} {W v : Field}

namespace Cells.Lines
variable (hc : c.Lines)
include hc

lemma bounded_field (h : SlowJacobi (c.U W) v) (hb : BoundedField v) :
    c.DifferenceField (c.normalized W) (c.normalized W) 0 (c.normalized v) := by
  have hd := hc.slow_field h one_pos
  obtain ⟨A,hA⟩ := hb.rescale c.v₀⁻¹ c.unitScale
  refine ⟨hd.1,hd.2.1,|A|+1,by positivity,fun x => ?_⟩
  rw [normalize_eq]
  simp only [zero_mul,Real.exp_zero,mul_one]
  exact (hA x trivial).trans ((le_abs_self A).trans (lt_add_one _).le)

lemma pulse_bounded_injective (hw : Pulse c.upper W) :
    ∃ z : ℝ, ∀ v, SlowJacobi (c.U W) v → BoundedField v →
      observe (c.normalized v) z = 0 → v = 0 := by
  obtain ⟨z,hz⟩ := hw.fades hc (1/4) (by norm_num)
  have hn := hc.normalized hw.1
  have bg : Background c (c.normalized W) (c.normalized W) := ⟨hc,hc.rank_bounds,hn,hn⟩
  refine ⟨z,fun v hv hb he => ?_⟩
  have hm (t : ℝ) (ht : z ≤ t) (s : ℝ) :
      1/2 ≤ meanPotential c (c.normalized W) (c.normalized W) (s,t) := by
    simp only [meanPotential,Pi.sub_apply,liftLine]
    linarith only [hc.V_min s,(abs_le.mp (hz t ht s)).2]
  have hh := bg.one (hc.bounded_field hv hb) hm he
  rw [← hc.unscale_normalized v,hh]
  ext x
  simp [unscale,dilate]

lemma pulse_even_zero (hq : c.PulseStatement) (he : EvenZ v) (hb : BoundedField v)
    (hv : SlowJacobi (c.U c.Q) v) : v = 0 := by
  have hw := ((hq.2.1 _).mpr rfl).1
  obtain ⟨z,hz⟩ := hc.pulse_bounded_injective hw
  have hd := hw.1.1.1.differentiable (by decide)
  have hk : CellKernel none (c.U c.Q) (dy c.Q) :=
    hw.1.dy_kernel hc.isUpper trivial (hw.decays hc.isUpper)
  have hψ : observe (c.normalized (dy c.Q)) z ≠ 0 := fun e =>
    (hw.varies hc.isUpper).dy_ne hd (hz _ (hk.slow hc hw.1) (hc.kernel_bounded hw.1 hk) e)
  let a := observe (c.normalized v) z / observe (c.normalized (dy c.Q)) z
  have ha := hk.smul a
  have hn := hc.normalized hw.1
  have he' := congrArg Prod.fst (observe_sub ((hc.bounded_field hv hb).higher hc hn hn le_rfl 1)
    ((hc.kernel_field hw.1 ha).higher hc hn hn le_rfl 1) z)
  simp only [data_eq,Prod.fst_sub,normalized_smul,observe_smul] at he'
  have hm : v = a • dy c.Q := by
    apply sub_eq_zero.mp
    apply hz _ (hv.sub (ha.slow hc hw.1)) (hb.sub (hc.kernel_bounded hw.1 ha))
    rw [normalized_sub,normalized_smul,he']
    unfold a
    rw [div_mul_cancel₀ _ hψ,sub_self]
  ext ⟨s,t⟩
  have hh := he s t
  simp only [hm,Pi.smul_apply,smul_eq_mul,hq.2.2.1.odd hd,Pi.zero_apply] at hh ⊢
  linarith

end Cells.Lines
end Tangential
