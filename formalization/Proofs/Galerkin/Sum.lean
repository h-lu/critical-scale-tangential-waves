module
public import Proofs.Galerkin.Estimate

/-! Finite-dimensional trial spaces and their exact two quadratic forms. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open Set Filter MeasureTheory
open scoped ContDiff
variable {c : Cells} {T : ℝ} {f g : Field} {ι : Type*}

lemma regular_sum (hc : c.Lines) (ht : 0 < T) (s : Finset ι) {u : ι → Field}
    (hu : ∀ i, Regular c.upper T (u i)) :
    Regular c.upper T (∑ i ∈ s, u i) ∧
      A c.upper (∑ i ∈ s, u i) = ∑ i ∈ s, A c.upper (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,A_zero,and_true]; exact Regular.zero _ ht
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,A_add _ (hu i).base.smooth ih.1.base.smooth,ih.2]
    exact ⟨(hu i).add hc.isUpper.smooth ih.1,rfl⟩

namespace Frame
variable (b : Frame c T) (s : Finset Index)

def synth : (↥s → ℝ) →ₗ[ℝ] Field where
  toFun a := ∑ i : ↥s, a i • b.vec i
  map_add' a d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]; rfl

def diag (a : ↥s → ℝ) : ↥s → ℝ := fun i => b.level i*a i
def coeff (_b : Frame c T) (s : Finset Index) (f : Field) : ↥s → ℝ :=
  fun i => pair (some T) f (_b.vec i)
def proj (f : Field) := b.synth s (b.coeff s f)

lemma synth_eq (a : ↥s → ℝ) : b.synth s a = ∑ i : ↥s, a i • b.vec i := rfl

lemma reg (a : ↥s → ℝ) : Regular c.upper T (b.synth s a) :=
  (regular_sum b.lines b.pos Finset.univ (fun i : ↥s => (b.regular i).smul (a i))).1

lemma apply_A (a : ↥s → ℝ) : A c.upper (b.synth s a) = b.synth s (b.diag s a) := by
  rw [synth_eq,(regular_sum b.lines b.pos Finset.univ
    (fun i : ↥s => (b.regular i).smul (a i))).2,synth_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A_smul,b.op,smul_smul,mul_comm]; rfl

lemma pair_vec (a : ↥s → ℝ) (j : ↥s) :
    pair (some T) (b.synth s a) (b.vec j) = a j := by
  rw [synth_eq,combo_pair (fun i : ↥s => b.basis.l2 i)
    (fun i j h => b.basis.orth i j (fun he => h (Subtype.ext he))),b.basis.unit,mul_one]

lemma pair_synth (a : ↥s → ℝ) (hf : L2Cell (some T) f) :
    pair (some T) (b.synth s a) f = ∑ i : ↥s, a i * pair (some T) (b.vec i) f :=
  pair_linear _ (fun i : ↥s => b.basis.l2 i) hf

lemma gram (a d : ↥s → ℝ) :
    pair (some T) (b.synth s a) (b.synth s d) = ∑ i : ↥s, a i*d i := by
  rw [b.pair_synth s a (b.reg s d).base.l2]
  exact Finset.sum_congr rfl fun i _ => by rw [pair_comm,b.pair_vec]

lemma mass (a : ↥s → ℝ) : N T (b.synth s a)^2 = ∑ i : ↥s, a i^2 := by
  rw [massNorm_sq,b.gram]; simp only [sq]

lemma energy (a : ↥s → ℝ) :
    E c.upper T (b.synth s a) = ∑ i : ↥s, b.level i*a i^2 := by
  rw [(b.reg s a).base.value,b.apply_A,b.gram]
  exact Finset.sum_congr rfl fun i _ => by simp only [diag]; ring

lemma project (f : Field) :
    b.proj s f = ∑ i ∈ s, pair (some T) f (b.vec i) • b.vec i := by
  rw [proj,synth_eq]
  exact Finset.sum_attach s (fun i => pair (some T) f (b.vec i) • b.vec i)

lemma coeff_synth (a : ↥s → ℝ) : b.coeff s (b.synth s a) = a :=
  funext (b.pair_vec s a)

lemma pair_proj (hf : L2Cell (some T) f) (a : ↥s → ℝ) :
    pair (some T) (b.proj s f) (b.synth s a) = pair (some T) f (b.synth s a) := by
  rw [proj,b.gram,pair_comm,b.pair_synth s a hf]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,pair_comm]; rfl

end Frame
end Tangential.Galerkin

