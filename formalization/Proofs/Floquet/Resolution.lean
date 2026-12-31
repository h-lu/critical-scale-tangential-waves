module
public import Proofs.Floquet.Equation

/-! An ordered orthonormal system with physical twisted representatives. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

structure Resolution (T β : ℝ) (U : Field) where
  pos : 0 < T
  matched : Matched U
  k : ℝ
  basis : HilbertBasis ℕ ℂ (Space T)
  l : ℕ → ℝ
  mono : Monotone l
  top : Tendsto l atTop atTop
  v : ℕ → CField
  mode : ∀ i, TwistMode T β U (l i) (v i)
  bound : ∀ i, ∃ B, ∀ p, ‖v i p‖ ≤ B
  rep : ∀ i, Rep k (basis i) (v i)

variable {T β a : ℝ} {U W : Field} {c : Cells}

theorem resolution (hc : c.Lines) (hw : PositiveCell c.upper W) (ht : 0 < T)
    (hp : Period W T) (β : ℝ) : Nonempty (Resolution T β (c.U W)) := by
  obtain ⟨b⟩ := Galerkin.frame hc ht
  let w : D T := ⟨W,hw.core hc.isUpper hp⟩
  let k := tau*β/T
  have hk : k*T=tau*β := div_mul_cancel₀ _ ht.ne'
  obtain ⟨o⟩ := ordered b (b.input w) k
  exact ⟨ht,(hc.matched_iff W).mpr (Or.inr hw),k,o.basis,o.level,o.mono,o.top,
    fun i => lift b k (o.source i),o.mode hk,fun i => lift_bounded b k _,o.rep⟩

lemma fst_sum {ι : Type*} (s : Finset ι) (f : ι → CJet) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := map_sum (LinearMap.fst ℂ _ _) _ _

lemma E_sum {f : CJet} {ι : Type*} {g : ι → CJet} (hu : Matched U) (hf : TwistDomain T β f)
    (s : Finset ι) (hg : ∀ i ∈ s, TwistDomain T β (g i)) :
    E T U f (∑ i ∈ s, g i) = ∑ i ∈ s, E T U f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,E,pairing,dot,Function.comp_def,Pi.zero_apply,Prod.fst_zero,
      Prod.snd_zero,Complex.zero_re,Complex.zero_im]
    simp
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,E_comm,
      E_add hu (hg i (by simp)) (TwistDomain.sum hf.1 s hs) hf,E_comm _ _ (g i),
      E_comm _ _ (∑ j ∈ s, g j),ih hs]

namespace Resolution
variable (r : Resolution T β U) {x : Space T} {f : CJet}
variable {ι : Type*} {j : ι → ℕ}

def jetSum (j : ι → ℕ) (s : Finset ι) (z : ι → ℂ) : CJet :=
  ∑ i ∈ s, z i • cjet (r.v (j i))
def vecSum (j : ι → ℕ) (s : Finset ι) (z : ι → ℂ) : Space T :=
  ∑ i ∈ s, z i • r.basis (j i)
def coef (x : Space T) (i : ℕ) : ℂ := ⟪r.basis i,x⟫_ℂ

lemma dom (i : ℕ) : TwistDomain T β (cjet (r.v i)) :=
  (r.mode i).1.domain r.pos r.matched

lemma domSum (j : ι → ℕ) (s : Finset ι) (z : ι → ℂ) :
    TwistDomain T β (r.jetSum j s z) :=
  TwistDomain.sum r.pos s (fun i _ => (r.dom (j i)).smul _)

lemma repSum (j : ι → ℕ) (s : Finset ι) (z : ι → ℂ) :
    Rep r.k (r.vecSum j s z) (r.jetSum j s z).1 := by
  rw [jetSum,fst_sum]
  exact Rep.sum s (fun i _ => (r.rep (j i)).smul _)

lemma coef_sum (hj : Function.Injective j) {s : Finset ι} (z : ι → ℂ) {i : ι} (hi : i ∈ s) :
    r.coef (r.vecSum j s z) (j i) = z i := by
  rw [coef,vecSum,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_right,inner_self_eq_norm_sq_to_K,r.basis.orthonormal.1]
    simp
  intro l _ hl
  rw [inner_smul_right,r.basis.orthonormal.2 (hj.ne hl.symm),mul_zero]

lemma off_sum {s : Finset ι} (z : ι → ℂ) {m : ℕ} (hm : ∀ i ∈ s, m ≠ j i) :
    r.coef (r.vecSum j s z) m = 0 := by
  rw [coef,vecSum,inner_sum]
  exact Finset.sum_eq_zero fun i hi => by
    rw [inner_smul_right,r.basis.orthonormal.2 (hm i hi),mul_zero]

lemma coef_zero (x : Space T) (hx : ∀ i, r.coef x i = 0) : x = 0 := by
  have h := (r.basis.hasSum_repr x).tsum_eq
  unfold coef at hx
  simp only [HilbertBasis.repr_apply_apply,hx,zero_smul,tsum_zero] at h
  exact h.symm

lemma inner_sum_term (i : ℕ) (z : ℂ) (hx : r.coef x i = z) :
    (⟪x,z • r.basis i⟫_ℂ).re = ‖z‖^2 := by
  rw [inner_smul_right,← inner_conj_symm,show ⟪r.basis i,x⟫_ℂ = z from hx,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end Resolution
end Tangential.Floquet
