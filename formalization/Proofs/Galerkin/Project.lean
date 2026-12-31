module
public import Proofs.Galerkin.Sum

/-! Projection estimates on every element of the weak form domain. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open MeasureTheory Set Filter
open scoped Topology
variable {c : Cells} {T : ℝ} {v : Jet} {f g : Field}
variable (b : Frame c T) (s : Finset Index)

lemma regular_proj (f : Field) : Regular c.upper T (b.proj s f) := b.reg s _

lemma proj_norm (hf : L2Cell (some T) f) : N T (b.proj s f) ≤ N T f := by
  have hh := b.pair_proj s hf (b.coeff s f)
  change pair (some T) (b.proj s f) (b.proj s f) = pair (some T) f (b.proj s f) at hh
  have h1 := pair_abs_le hf (b.regular_proj s f).base.l2
  rw [← hh,← massNorm_sq,abs_of_nonneg (sq_nonneg _)] at h1
  nlinarith only [h1,massNorm_nonneg (some T) f]

lemma err_energy (hv : CellForm (some T) v) :
    cellQ (some T) (liftLine c.upper) (v-jet (b.proj s v.1)) =
      cellQ (some T) (liftLine c.upper) v - E c.upper T (b.proj s v.1) := by
  have hs := (b.regular_proj s v.1).base
  have ho : Tangential.energy (some T) (liftLine c.upper) (jet (b.proj s v.1)) v =
      E c.upper T (b.proj s v.1) := by
    rw [energy_comm,hs.weak hv,hs.value,proj,b.apply_A]
    exact (b.pair_proj s hv.l2 _).symm
  rw [← energy_self,residual_energy b.lines.1.lift hv hs.form,ho,energy_self]
  rw [energy_comm,energy_sub b.lines.1.lift hv hs.form hs.form,energy_comm _ _ v,ho,energy_self]
  exact sub_self _

lemma proj_energy (hv : CellForm (some T) v) :
    E c.upper T (b.proj s v.1) ≤ cellQ (some T) (liftLine c.upper) v := by
  apply sub_nonneg.mp
  rw [← b.err_energy s hv]
  exact (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans
    (b.lines.unit_coercive (hv.sub (b.regular_proj s _).base.form))

lemma error (hv : CellForm (some T) v) {R : ℝ} (hs : ∀ i, b.level i < R → i ∈ s) :
    R*N T (v.1-b.proj s v.1)^2 ≤ cellQ (some T) (liftLine c.upper) v := by
  have h := (b.regular_proj s v.1).base
  have he := b.basis.minmax b.lines.1.lift b.strong (hv.sub h.form) (a := R) (by
    intro i hi
    change pair (some T) (v.1-b.proj s v.1) (b.vec i) = 0
    rw [pair_sub hv.l2 h.l2 (b.basis.l2 _)]
    apply sub_eq_zero.mpr
    exact (b.pair_vec s (b.coeff s v.1) ⟨i,hs i hi⟩).symm)
  rw [b.err_energy s hv] at he
  rw [massNorm_sq,pair_self]
  exact he.trans (sub_le_self _ (nonneg b.lines h.form))

lemma residual (hf : L2Cell (some T) f) :
    N T (f-b.proj s f)^2 = pair (some T) f f - ∑ i ∈ s, pair (some T) f (b.vec i)^2 := by
  have h := (b.regular_proj s f).base.l2
  have he : pair (some T) (b.proj s f) (b.proj s f) = pair (some T) f (b.proj s f) :=
    b.pair_proj s hf (b.coeff s f)
  have hh : pair (some T) (b.proj s f) (b.proj s f) = ∑ i ∈ s, pair (some T) f (b.vec i)^2 := by
    rw [← massNorm_sq,proj,b.mass]
    exact Finset.sum_attach s (fun i => pair (some T) f (b.vec i)^2)
  rw [massNorm_sq,pair_sub hf h (hf.sub h),pair_comm _ f,pair_sub hf h hf,
    pair_comm _ (b.proj s f) (f-b.proj s f),pair_sub hf h h,pair_comm _ (b.proj s f) f,← he,hh]
  ring

lemma convergence (hf : L2Cell (some T) f) :
    Tendsto (fun s => N T (f-b.proj s f)) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : Finset Index => ∑ i ∈ s, pair (some T) f (b.vec i)^2) atTop
      (𝓝 (pair (some T) f f)) := b.basis.parseval hf
  have he := (tendsto_const_nhds (x := pair (some T) f f)).sub ht
  have hh (s : Finset Index) := b.residual s hf
  simpa only [← hh,sub_self,Real.sqrt_zero,Real.sqrt_sq (massNorm_nonneg _ _)] using he.sqrt

end Tangential.Galerkin.Frame

