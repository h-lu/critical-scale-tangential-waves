module
public import Proofs.Limit.Poisson

/-! A convergent sequence of constrained maxima on increasing trial spaces. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory Filter Set
open scoped ContDiff Topology
variable {c : Cells} {T : ℝ} {f : Field} {F : ℕ → Field} {s : ℕ → Finset Index} {b : Frame c T}

structure Maximizers (b : Frame c T) (s : ℕ → Finset Index) (F : ℕ → Field) (f : Field) : Prop where
  cofinal : Tendsto s atTop atTop
  best : ∀ n, b.Maximum (s n) (F n)
  lower : ∀ n, cubic T b.seed ≤ cubic T (F n)
  mass : InMass (some T) F f
  uniform : TendstoUniformly F f atTop

lemma Frame.exists_maximizers (b : Frame c T) : ∃ s F f, Maximizers b s F f := by
  obtain ⟨r,_,hr⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Index)
  let s := fun n => insert ((0,0) : Index) (r n)
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => Finset.subset_insert _ _) hr
  choose F hF hL using fun n => b.maximum (s n) (Finset.mem_insert_self ..)
  obtain ⟨φ,f,hφ,hm,hu⟩ := extract (F := F) b (fun n => (hF n).regular) (fun n => (hF n).norm.le)
    (fun n => (hF n).op_bound (hL n))
  exact ⟨s ∘ φ,F ∘ φ,f,hs.comp hφ.tendsto_atTop,fun n => hF (φ n),fun n => hL (φ n),hm,hu⟩

namespace Maximizers
variable (h : Maximizers b s F f)
include h

lemma regular (n : ℕ) : Regular c.upper T (F n) := (h.best n).regular
lemma continuous : Continuous f :=
  h.uniform.continuous (Frequently.of_forall fun n => (h.regular n).smooth.continuous)
lemma periodic : Period f T := by
  ext x
  have hp (n : ℕ) : F n (x.1,x.2+T) = F n x := congrFun (h.regular n).base.allow.2 x
  exact tendsto_nhds_unique (h.uniform.tendsto_at (x.1,x.2+T))
    ((h.uniform.tendsto_at x).congr' (Eventually.of_forall fun n => (hp n).symm))

lemma uniform_bound : ∃ C : ℝ, ∀ n x, |F n x| ≤ C := by
  refine ⟨Real.sqrt (2*T⁻¹+4)*((T⁻¹+2)/cubic T b.seed),fun n x =>
    ((h.regular n).sup_bound b.lines x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((h.best n).op_bound (h.lower n)) (Real.sqrt_nonneg _)

lemma bounded : BoundedField f := by
  obtain ⟨C,hC⟩ := h.uniform_bound
  exact ⟨C,fun x _ => le_of_tendsto' (h.uniform.tendsto_at x).abs (fun n => hC n x)⟩

lemma mul {G : ℕ → Field} {g : Field} (hg : InMass (some T) G g) :
    InMass (some T) (fun n => F n * G n) (f*g) := by
  obtain ⟨C,hC⟩ := h.uniform_bound
  exact hg.mul_bounded (fun n => (h.regular n).smooth.continuous) hC h.uniform

lemma convergence : Tendsto (fun n => cubic T (F n)) atTop (𝓝 (cubic T f)) :=
  (h.mul h.mass).pair h.mass

lemma positive : 0 < cubic T f := b.seed_pos.trans_le (ge_of_tendsto' h.convergence h.lower)

lemma operator : InMass (some T) (fun n => A c.upper (F n)) ((cubic T f)⁻¹ • (f*f)) := by
  have he (n : ℕ) : A c.upper (F n) = (cubic T (F n))⁻¹ • b.proj (s n) (F n*F n) := by
    rw [(h.best n).equation,inv_smul_smul₀ (h.best n).positive.ne']
  simp_rw [he]
  exact (b.moving_limit h.cofinal (h.mul h.mass)).smul (h.convergence.inv₀ h.positive.ne')

lemma quadratic (v : Jet) (hv : CellForm (some T) v) :
    2*cubic T f*tri T v.1 v.1 f ≤ cubic T f^2*cellQ (some T) (liftLine c.upper) v +
      tri T f f v.1^2 := by
  let G := fun n => b.proj (s n) v.1
  have hg : InMass (some T) G v.1 := b.project_limit h.cofinal hv.l2
  have hp := (h.mul hg).pair hg
  have hq := (h.mul h.mass).pair hg
  have hm := h.convergence
  rw [tri_swap T v.1]
  refine le_of_tendsto_of_tendsto ((hm.const_mul 2).mul hp)
    (((hm.pow 2).mul_const _).add (hq.pow 2)) (Eventually.of_forall fun n => ?_)
  have hh := (h.best n).hessian hv
  rw [tri_swap T (b.proj _ _)] at hh
  exact hh

end Maximizers
end Tangential.Galerkin

