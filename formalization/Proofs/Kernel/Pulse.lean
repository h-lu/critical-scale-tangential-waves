module
public import Proofs.Kernel.Bound

/-! The pulse nullspace, including all non-centred translates and the
unrestricted real L² operator domain in the challenge. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Data
open scoped ContDiff
variable {t : Option ℝ} {U W u v : Field} {c : Cells} {a z : ℝ}

lemma CellKernel.sub (hu : CellKernel t U u) (hv : CellKernel t U v) :
    CellKernel t U (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

lemma Cells.normalized_smul (c : Cells) (u : Field) (a : ℝ) :
    c.normalized (a • u) = a • c.normalized u := by
  ext x; simp only [normalized,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

lemma Cells.normalized_sub (c : Cells) (u v : Field) :
    c.normalized (u-v) = c.normalized u - c.normalized v := by
  ext x; simp only [normalized,Pi.sub_apply,sub_div]

lemma Data.observe_smul (u : Field) (a z : ℝ) : observe (a • u) z = a*observe u z := by
  simp only [observe,dot,row,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

namespace Cells.Lines
variable (hc : c.Lines) (hr : c.RankBounds) (hw : Pulse c.upper W)
include hc

lemma kernel_difference (h : PositiveCell c.upper W)
    (hu : CellKernel t (c.U W) u) (hv : CellKernel t (c.U W) v) (a z : ℝ) :
    observe (c.normalized (u-a • v)) z =
      observe (c.normalized u) z - a*observe (c.normalized v) z := by
  have hn := hc.normalized h
  have he := congrArg Prod.fst (observe_sub ((hc.kernel_field h hu).higher hc hn hn le_rfl 1)
    ((hc.kernel_field h (hv.smul a)).higher hc hn hn le_rfl 1) z)
  simp only [data_eq,Prod.fst_sub,normalized_smul] at he
  rw [normalized_sub,normalized_smul,he,observe_smul]

include hw hr
lemma pulse_injective :
    ∃ z : ℝ, ∀ v, CellKernel none (c.U W) v → observe (c.normalized v) z = 0 → v = 0 := by
  obtain ⟨z,hz⟩ := hw.fades hc (1/4) (by norm_num)
  have hn := hc.normalized hw.1
  have bg : Background c (c.normalized W) (c.normalized W) := ⟨hc,hr,hn,hn⟩
  refine ⟨z,fun v hv he => ?_⟩
  have hm (t : ℝ) (ht : z ≤ t) (s : ℝ) :
      1/2 ≤ meanPotential c (c.normalized W) (c.normalized W) (s,t) := by
    simp only [meanPotential,Pi.sub_apply,liftLine]
    linarith only [hc.V_min s,(abs_le.mp (hz t ht s)).2]
  have hh := bg.one (hc.kernel_field hw.1 hv) hm he
  rw [← hc.unscale_normalized v,hh]
  ext x
  simp [unscale,dilate]

theorem pulse_kernel :
    dy W ≠ 0 ∧ ∀ v, CellKernel none (c.U W) v ↔ ∃ a : ℝ, v = a • dy W := by
  have hd := (hw.varies hc.isUpper).dy_ne (hw.1.1.1.differentiable (by decide))
  have hk : CellKernel none (c.U W) (dy W) :=
    hw.1.dy_kernel hc.isUpper trivial (hw.decays hc.isUpper)
  obtain ⟨z,hz⟩ := hc.pulse_injective hr hw
  have hp : observe (c.normalized (dy W)) z ≠ 0 := fun he => hd (hz _ hk he)
  refine ⟨hd,fun v => ⟨fun hv => ?_,?_⟩⟩
  · let a := observe (c.normalized v) z / observe (c.normalized (dy W)) z
    refine ⟨a,sub_eq_zero.mp (hz _ (hv.sub (hk.smul a)) ?_)⟩
    rw [hc.kernel_difference hw.1 hv hk]
    unfold a
    rw [div_mul_cancel₀ _ hp,sub_self]
  rintro ⟨a,rfl⟩
  exact hk.smul a

end Cells.Lines
end Tangential

