module
public import Proofs.Galerkin.Project

/-! Compactness in L² on a cylinder from the spectral tail estimate. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {c : Cells} {T R : ℝ} {v : Jet}
variable (b : Frame c T)

def realize (s : Finset Index) : (↥s → ℝ) →ₗ[ℝ] H T where
  toFun a := (b.reg s a).base.l2.toLp _
  map_add' a d := by
    apply Lp.ext
    exact (b.reg s (a+d)).base.l2.coeFn_toLp.trans ((EventuallyEq.of_eq (map_add (b.synth s) a d)).trans
      ((Lp.coeFn_add ..).trans ((b.reg s a).base.l2.coeFn_toLp.add
        (b.reg s d).base.l2.coeFn_toLp)).symm)
  map_smul' r a := by
    apply Lp.ext
    exact (b.reg s (r • a)).base.l2.coeFn_toLp.trans ((EventuallyEq.of_eq (map_smul (b.synth s) r a)).trans
      ((Lp.coeFn_smul r _).trans (EventuallyEq.rfl.smul (b.reg s a).base.l2.coeFn_toLp)).symm)

def unitSet (c : Cells) (T : ℝ) : Set (H T) := {x | ∃ v, CellForm (some T) v ∧
  cellQ (some T) (liftLine c.upper) v ≤ 1 ∧ (x : Field) =ᵐ[volume.restrict (region (some T))] v.1}

lemma coeff_le (hv : CellForm (some T) v) (he : cellQ (some T) (liftLine c.upper) v ≤ 1)
    (i : Index) : |pair (some T) v.1 (b.vec i)| ≤ 1 := by
  have hu := (b.lines.unit_coercive hv).trans he
  have h1 : N T v.1 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)).trans hu
  have h2 : N T (b.vec i) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [massNorm_sq,b.basis.unit,one_pow]
  exact (pair_abs_le hv.l2 (b.basis.l2 _)).trans
    ((mul_le_of_le_one_left (massNorm_nonneg _ _) h1).trans h2)

theorem compact (b : Frame c T) : IsCompact (closure (unitSet (c := c) (T := T))) := by
  classical
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε he
  let R := 8/ε^2
  have hr : 0 < R := by unfold R; positivity
  let s := (b.finite R).toFinset
  let S : Set (↥s → ℝ) := {a | ∀ i, a i ∈ Icc (-1) 1}
  have hc : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨t,ht,hcov⟩ := Metric.totallyBounded_iff.mp
    (hc.image (b.realize s).continuous_of_finiteDimensional).totallyBounded (ε/2) (half_pos he)
  refine ⟨t,ht,?_⟩
  rintro x ⟨v,hv,hg,hx⟩
  have hm : b.coeff s v.1 ∈ S := fun i => abs_le.mp (b.coeff_le hv hg i)
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem (b.realize s) hm))
  refine mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball.mpr ?_⟩
  let z := b.realize s (b.coeff s v.1)
  have hz : (z : Field) =ᵐ[volume.restrict (region (some T))] b.proj s v.1 :=
    (b.regular_proj s v.1).base.l2.coeFn_toLp
  have hs : ∀ i, b.level i < R → i ∈ s := fun i hi => (b.finite R).mem_toFinset.mpr hi.le
  have hl := (b.error s hv hs).trans hg
  have hd : dist x z < ε/2 := by
    rw [dist_eq_norm,← massNorm_of_ae ((Lp.coeFn_sub x z).trans (hx.sub hz))]
    by_contra! hn
    have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hr.le).trans hl
    rw [show R * (ε/2)^2 = 2 by unfold R; field_simp; ring] at h2
    norm_num at h2
  exact (dist_triangle x z y).trans_lt (by linarith only [hd,show dist z y < ε/2 from hh])

end Tangential.Galerkin.Frame

