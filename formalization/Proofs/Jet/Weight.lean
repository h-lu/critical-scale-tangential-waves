module
public import Proofs.Blowup.Sharp

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- The parameter y labels the base point on the curve. The Cartesian
coordinate z is measured in units h about this base point. -/
abbrev Sheet := ℝ → Field
abbrev Family := ℝ → Sheet

def W (z : Pt) := 1 + ‖z‖

lemma one_le (z : Pt) : 1 ≤ W z := le_add_of_nonneg_right (norm_nonneg _)
lemma pos (z : Pt) : 0 < W z := one_pos.trans_le (one_le z)
lemma norm_le (z : Pt) : ‖z‖ ≤ W z := le_add_of_nonneg_left zero_le_one

lemma inc {m n : ℕ} (h : m ≤ n) (z : Pt) : W z ^ m ≤ W z ^ n :=
  pow_le_pow_right₀ (one_le z) h

def Major (C : ℝ) (n : ℕ) (f : Sheet) :=
  ∀ y z, |f y z| ≤ C * W z ^ n

def Nice (f : Sheet) : Prop :=
  (∀ y, ContDiff ℝ ∞ (f y)) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n, Major C n f

def On (δ h : ℝ) (P : ℝ → Pt → Prop) :=
  ∀ y z, h * ‖z‖ ≤ δ → P y z

def Moderate (δ : ℝ) (F : Family) :=
  ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    On δ h (fun y z => |F h y z| ≤ C * W z ^ n)

def fixed (f : Sheet) : Family := fun _ => f
def step (F : Family) (f : Sheet) : Family := fun h => h⁻¹ • (F h - f)

variable {f g : Sheet} {F G : Family} {δ h a b C D : ℝ} {n m : ℕ} {z : Pt}

lemma step_val (h : ℝ) (y : ℝ) (z : Pt) :
    step F f h y z = (F h y z - f y z)/h := by rw [div_eq_inv_mul]; rfl

lemma split (hp : 0 < h) (y : ℝ) (z : Pt) :
    F h y z = f y z + h * step F f h y z := by
  rw [step_val,mul_div_cancel₀ _ hp.ne',add_sub_cancel]

lemma add_bound (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : |a| ≤ C * W z ^ n)
    (hb : |b| ≤ D * W z ^ m) : |a|+|b| ≤ (C+D) * W z ^ (n+m) := by
  rw [add_mul]
  exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left (inc (Nat.le_add_right ..) z) hC))
    (hb.trans (mul_le_mul_of_nonneg_left (inc (Nat.le_add_left ..) z) hD))

lemma mul_bound (ha : |a| ≤ C * W z ^ n) (hb : |b| ≤ D * W z ^ m) :
    |a*b| ≤ (C*D) * W z ^ (n+m) := by
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma Nice.zero : Nice 0 :=
  ⟨fun _ => contDiff_const,1,one_pos,0,by simp [Major]⟩

lemma Nice.add (hf : Nice f) (hg : Nice g) : Nice (f+g) := by
  obtain ⟨hs,C,hC,n,hf⟩ := hf
  obtain ⟨ht,D,hD,m,hg⟩ := hg
  exact ⟨fun y => (hs y).add (ht y),C+D,add_pos hC hD,n+m,
    fun y z => (abs_add_le ..).trans (add_bound hC.le hD.le (hf y z) (hg y z))⟩

lemma Nice.neg (hf : Nice f) : Nice (-f) := by
  obtain ⟨hs,C,hC,n,hf⟩ := hf
  exact ⟨fun y => (hs y).neg,C,hC,n,fun y z => by simpa using hf y z⟩

lemma Nice.mul (hf : Nice f) (hg : Nice g) : Nice (f*g) := by
  obtain ⟨hs,C,hC,n,hf⟩ := hf
  obtain ⟨ht,D,hD,m,hg⟩ := hg
  exact ⟨fun y => (hs y).mul (ht y),C*D,mul_pos hC hD,n+m,
    fun y z => mul_bound (hf y z) (hg y z)⟩

lemma Nice.moderate (hf : Nice f) (δ : ℝ) : Moderate δ (fixed f) := by
  obtain ⟨_,C,hC,n,hf⟩ := hf
  exact ⟨C,hC,n,Eventually.of_forall fun _ y z _ => hf y z⟩

end Tangential.Wall.Jet
