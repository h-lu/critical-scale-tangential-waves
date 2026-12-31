module
public import Proofs.Jet.Ray

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {F : Family} {δ h : ℝ} {n : ℕ}

def partialSum (f : ℕ → Sheet) (n : ℕ) : Family :=
  fun t y z => ∑ k ∈ Finset.range n, t^k * f k y z

lemma partialSum_succ (f : ℕ → Sheet) (n : ℕ) (t y : ℝ) (z : Pt) :
    partialSum f (n+1) t y z = f 0 y z + t * partialSum (fun i => f (i+1)) n t y z := by
  simp only [partialSum,Finset.sum_range_succ',pow_zero,one_mul,Finset.mul_sum,pow_succ',
    mul_assoc,add_comm]

def Approx (δ : ℝ) (n : ℕ) (F G : Family) :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ),
    On δ t (fun y z => |F t y z - G t y z| ≤ t^n * (C * W z ^ m))

lemma cancel_head {f : ℕ → Sheet} (hp : 0 < h) (y : ℝ) (z : Pt) :
    F h y z - partialSum f (n+1) h y z =
      h * (step F (f 0) h y z - partialSum (fun i => f (i+1)) n h y z) := by
  rw [partialSum_succ,mul_sub,step_val,mul_div_cancel₀ _ hp.ne']
  ring

lemma Approx.next {f : ℕ → Sheet} (ha : Approx δ (n+1) F (partialSum f (n+1))) :
    Approx δ n (step F (f 0)) (partialSum (fun i => f (i+1)) n) := by
  obtain ⟨C,hC,m,hb⟩ := ha
  refine ⟨C,hC,m,?_⟩
  filter_upwards [hb,small_one] with t ht hp y z hz
  have he := ht y z hz
  dsimp only at he
  rwa [cancel_head hp.1,abs_mul,abs_of_pos hp.1,pow_succ' t,mul_assoc,
    mul_le_mul_iff_right₀ hp.1] at he

lemma Approx.expands {f : ℕ → Sheet} (ha : Approx δ n F (partialSum f n))
    (hf : ∀ i, Nice (f i)) : Expands δ n F := by
  induction n generalizing F f with
  | zero =>
    obtain ⟨C,hC,m,hb⟩ := ha
    refine ⟨C,hC,m,?_⟩
    simpa [partialSum] using hb
  | succ n ih => exact ⟨f 0,hf 0,ih ha.next (fun i => hf _)⟩

end Tangential.Wall.Jet
