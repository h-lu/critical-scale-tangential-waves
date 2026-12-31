module
public import Proofs.InitialFull

/-! A change of length units and origin carries bounded classical
Jacobi fields in both directions, with no periodicity hypothesis. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {U v w W : Field} {r : ℝ} {c : Cells}

def BoundedJacobi (U v : Field) :=
  BoundedField v ∧ ContDiff ℝ 2 v ∧ ∀ p, -lap v p + 2*U p*v p = 0

namespace BoundedJacobi

lemma slow (h : BoundedJacobi U v) : SlowJacobi U v := ⟨h.2.1,h.2.2,h.1.subexp⟩

lemma add (h : BoundedJacobi U v) (g : BoundedJacobi U w) : BoundedJacobi U (v+w) :=
  ⟨h.1.add g.1,(h.slow.add g.slow).reg,(h.slow.add g.slow).eq⟩

lemma smul (h : BoundedJacobi U v) (a : ℝ) : BoundedJacobi U (a • v) :=
  ⟨h.1.scalar _,(h.slow.smul _).reg,(h.slow.smul _).eq⟩

lemma translated (h : BoundedJacobi U v) (z : ℝ) :
    BoundedJacobi (shift U z) (shift v z) := by
  obtain ⟨M,hM⟩ := h.1
  refine ⟨⟨M,fun p _ => hM (p.1,p.2+z) trivial⟩,smooth_shift h.2.1 z,fun p => ?_⟩
  rw [lap_shift h.2.1]
  exact h.2.2 _

lemma scaled (h : BoundedJacobi U v) (r : ℝ) :
    BoundedJacobi (r^2 • dilate U r) (dilate v r) := by
  obtain ⟨M,hM⟩ := h.1
  refine ⟨⟨M,fun p _ => hM (r*p.1,r*p.2) trivial⟩,smooth_dilate h.2.1 r,fun p => ?_⟩
  rw [lap_dilate h.2.1]
  simp only [Pi.smul_apply,smul_eq_mul,dilate]
  linear_combination r^2 * h.2.2 (r*p.1,r*p.2)

lemma scaled_iff (hr : 0 < r) (z : ℝ) :
    BoundedJacobi (r^2 • dilate (shift U z) r) v ↔
      ∃ u, BoundedJacobi U u ∧ v = dilate (shift u z) r := by
  constructor
  · intro h
    refine ⟨shift (dilate v r⁻¹) (-z),?_,?_⟩
    · have he : shift (r⁻¹^2 • dilate (r^2 • dilate (shift U z) r) r⁻¹) (-z) = U := by
        ext p
        simp only [shift,dilate,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr.ne',
          neg_add_cancel_right]
        field_simp
      have hh := (h.scaled r⁻¹).translated (-z)
      rwa [he] at hh
    ext p
    simp [dilate,shift,hr.ne']
  rintro ⟨u,hu,rfl⟩
  exact (hu.translated z).scaled r

lemma of_kernel {t : Option ℝ} (hc : c.Lines) (hw : PositiveCell c.upper W)
    (h : CellKernel t (c.U W) v) : BoundedJacobi (c.U W) v :=
  ⟨hc.kernel_bounded hw h,h.1,h.2.2.2⟩

lemma translation {T : ℝ} (hc : c.Lines) (hw : Wave c.upper W T) :
    BoundedJacobi (c.U W) (dy W) :=
  of_kernel hc hw.1 (hw.1.dy_kernel hc.isUpper
    (show Allowed (some T) W from ⟨hw.2.1,hw.2.2.1⟩)
    (show FiniteEnds (some T) W from hw.2.1))

end BoundedJacobi
end Tangential
