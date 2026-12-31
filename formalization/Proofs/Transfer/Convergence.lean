module
public import Proofs.Transfer.Existence

/-! Continuity of the two terms of the variational Hessian under expansion. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Galerkin
open scoped Topology
variable {c : Cells} {T : ℕ → ℝ} {F : ℕ → Field} {f W u : Field}
  {v : Jet} {R M : ℝ}

lemma IsUpper.product_bound {V : Line} (hV : IsUpper V) (hu : L2Cell none u)
    (hs : Wrap.supported R u) :
    ∃ G : Field, IntegrableOn G (region none) ∧
      ∀ W, PositiveCell V W → ∀ x, |u x * (W*W) x| ≤ G x := by
  obtain ⟨B,hB,hb⟩ := hV.amplitude_cap
  obtain ⟨C,hC,hc⟩ := hV.uniform_mixed B 1 hB one_pos 0 0
  let p := (Icc (-R) R).indicator (fun _ => (1:ℝ))
  have hi : Integrable p := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (measure_Icc_lt_top.ne))
  let q := fun s : ℝ => B^3*C*Real.exp (-1*|s|)
  have hj : Integrable q := (exp_abs_int one_pos).const_mul _
  have hprod : Integrable (fun x : Pt => q x.1 * p x.2) := hj.mul_prod hi
  refine ⟨fun x => u x^2 + q x.1 * p x.2,?_,?_⟩
  · exact hu.integrable_sq.add hprod.integrableOn
  intro W hw x
  have hp : Uniform univ W B := fun x _ => (hw.2.1.le_sup _).trans (hb _ hw)
  by_cases hx : x.2 ∈ Icc (-R) R
  · have hm : |W x| ≤ C * Real.exp (-1*|x.1|) := by simpa only [mixed,iteratedDeriv_zero] using (hc _ hw hp x)
    have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hp x trivial) 3)
      hm (abs_nonneg _) (pow_nonneg hB.le 3)
    have h2 : (|W x| * |W x|)^2 ≤ q x.1 := by unfold q; linarith only [h1]
    dsimp only
    rw [show p x.2 = 1 from indicator_of_mem hx _,mul_one,abs_mul,Pi.mul_apply,abs_mul]
    nlinarith only [h2,sq_abs (u x),sq_nonneg (|u x|-|W x| * |W x|),sq_nonneg (u x),
      sq_nonneg (|W x| * |W x|)]
  have hz := hs x (lt_of_not_ge fun h => hx (abs_le.mp h))
  simp [hz,p,hx]

lemma IsUpper.product_int {V : Line} (hV : IsUpper V) (hu : L2Cell none u)
    (hs : Wrap.supported R u) (hw : PositiveCell V W) : IntegrableOn (u*(W*W)) (region none) := by
  obtain ⟨_,hi,hb⟩ := hV.product_bound hu hs
  exact hi.mono' (hu.aestronglyMeasurable.mul (hw.1.1.continuous.mul
    hw.1.1.continuous).aestronglyMeasurable) (Eventually.of_forall (hb _ hw))

namespace Expanding
variable (h : Expanding c.upper T F f M) (hc : c.Lines)
include h hc

lemma pairing (hu : L2Cell none u) (hs : Wrap.supported R u) :
    Tendsto (fun n => pair none u (F n*F n)) atTop (𝓝 (pair none u (f*f))) := by
  obtain ⟨_,hi,hb⟩ := hc.isUpper.product_bound hu hs
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
    (fun n => Eventually.of_forall (hb _ (h.test n).cell)) ?_
  · exact hu.aestronglyMeasurable.mul
      (((h.test n).cell.1.1.continuous.mul (h.test n).cell.1.1.continuous).aestronglyMeasurable)
  exact Eventually.of_forall fun x => ((h.limit x).mul (h.limit x)).const_mul _

lemma energy (hv : CellForm none v) :
    Tendsto (fun n => cellQ none (c.U (F n)) v) atTop (𝓝 (cellQ none (c.U f) v)) := by
  obtain ⟨B,_,hb⟩ := hc.isUpper.amplitude_cap
  have he {g : Field} (hg : PositiveCell c.upper g) : cellQ none (c.U g) v =
      cellQ none (liftLine c.upper) v - 2*(∫ x in region none, v.1 x^2 * g x) := by
    have hi : IntegrableOn (fun x => v.1 x^2 * g x) (region none) :=
      hv.int_mass.mul_bdd hg.1.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => (hg.2.1.le_sup x).trans (hb _ hg))
    rw [q_eq,q_eq,← integral_const_mul,← integral_sub (hv.int_density hc.1.lift) (hi.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [density,Cells.U,Pi.sub_apply]
    ring
  simp_rw [he h.cell,fun n => he (h.test n).cell]
  exact tendsto_const_nhds.sub ((weighted_limit (F := F) (fun n =>
    (h.test n).cell.1.1.continuous.aestronglyMeasurable)
    (fun n x => ((h.test n).cell.2.1.le_sup x).trans (hb _ (h.test n).cell))
    h.limit hv.int_mass).const_mul 2)

end Expanding
end Tangential

