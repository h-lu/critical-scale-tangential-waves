module
public import Proofs.Fourier.Eigen

/-! From totality on representatives to convergence of the sums of squares.
The only completion is in the mass norm. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped RealInnerProductSpace
variable {t : Option ℝ} {ι : Type*} {b : ι → Field} {f g : Field}

structure RealBasis (t : Option ℝ) {ι : Type*} (b : ι → Field) : Prop where
  l2 : ∀ i, L2Cell t (b i)
  unit : ∀ i, pair t (b i) (b i) = 1
  orth : ∀ i j, i ≠ j → pair t (b i) (b j) = 0
  total : ∀ v, L2Cell t v → (∀ i, pair t v (b i) = 0) → v =ᵐ[volume.restrict (region t)] 0

abbrev HCell (t : Option ℝ) := Lp ℝ 2 (volume.restrict (region t))

lemma pair_of_ae {x y : HCell t} (hx : (x : Field) =ᵐ[volume.restrict (region t)] f)
    (hy : (y : Field) =ᵐ[volume.restrict (region t)] g) :
    ⟪x,y⟫ = pair t f g := by
  rw [L2.inner_def,pair]
  apply integral_congr_ae
  filter_upwards [hx,hy] with z hz hw
  rw [Real.inner_apply,hz,hw]

namespace RealBasis
variable (hb : RealBasis t b)
include hb

lemma delta [DecidableEq ι] (i j : ι) :
    pair t (b i) (b j) = if i = j then 1 else 0 := by
  split
  next h => rw [h,hb.unit]
  next h => exact hb.orth _ _ h

lemma hilbert : ∃ e : HilbertBasis ι ℝ (HCell t),
    ∀ i, (e i : Field) =ᵐ[volume.restrict (region t)] b i := by
  classical
  let u : ι → HCell t := fun i => (hb.l2 i).toLp _
  have hu (i : ι) : (u i : Field) =ᵐ[volume.restrict (region t)] b i := (hb.l2 i).coeFn_toLp
  have ho : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j =>
    (pair_of_ae (hu i) (hu j)).trans (hb.delta i j)
  have hz : (Submodule.span ℝ (range u))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply Lp.ext
    refine (hb.total v (Lp.memLp v) fun i => ?_).trans (Lp.coeFn_zero _ _ _).symm
    rw [← pair_of_ae (x := v) Filter.EventuallyEq.rfl (hu i)]
    exact (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span (mem_range_self i))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hz,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hu

theorem parseval (hf : L2Cell t f) :
    HasSum (fun i => pair t f (b i)^2) (pair t f f) := by
  obtain ⟨e,he⟩ := hb.hilbert
  have hh := e.hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
  simp_rw [pair_of_ae hf.coeFn_toLp hf.coeFn_toLp,
    fun i => pair_of_ae hf.coeFn_toLp (he i),fun i => pair_of_ae (he i) hf.coeFn_toLp,
    pair_comm t (b _) f,← sq] at hh
  exact hh

end RealBasis
end Tangential

