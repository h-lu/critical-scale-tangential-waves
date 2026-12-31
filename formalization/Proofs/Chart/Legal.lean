module
public import Proofs.Chart.Compute
public import Proofs.Small.Level

/-! From the finite chart checks to bounds on the coefficient sums.
All L² norms here refer to the full physical normal axis and angle. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Finset

def sign (s : Bool) : ℝ := if s then -1 else 1

namespace Data
variable {v : Data} {s : Bool}

structure Checked (v : Data) (s : Bool) : Prop where
  structural : v.structureTest s = true
  bounds : v.sizes s = true
  angular : ∀ i < 7, v.kcheck s i = true
  err : ∀ i < 14, v.error s i = true

def costU (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (i : ℕ) : ℝ :=
  v.budget s f i / (D:ℝ)
def costK (v : Data) (s : Bool) (i : ℕ) : ℝ := (v.kmax s i:ℝ)/10^6

def boxSize (s : Bool) : ℝ := (if s then 181 else 340)/100
def nearSize (s : Bool) : ℝ := (if s then 1 else 13)/100

structure Limits (v : Data) (s : Bool) : Prop where
  all : ∑ i ∈ range 7, v.costU s unit i ≤ boxSize s
  move : 2 * ∑ i ∈ range 6, v.costU s unit (i+1) ≤ nearSize s
  speed : ∑ i ∈ range 7, 10*(i:ℝ)*v.costU s unit i ≤ 1
  normals : ∑ i ∈ range 7, v.costU s normal i ≤ 1000
  dxSpeed : ∑ i ∈ range 7, 10*(i:ℝ)*v.costU s normal i ≤ 1000
  ang : ∑ i ∈ range 7, v.costK s i ≤ (if s then 3700 else 280)/1000
  tailK : ∑ i ∈ range 6, v.costK s (i+1) ≤ (if s then 25 else 140)/1000
  kSpeed : ∑ i ∈ range 7, 10*(i:ℝ)*v.costK s i ≤ 2

lemma costU_pos (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (i : ℕ) :
    0 ≤ v.costU s f i := by rw [costU,budget,D_cast,Int.ofNat_eq_natCast]; positivity

lemma costK_pos (v : Data) (s : Bool) (i : ℕ) :
    0 ≤ v.costK s i := by rw [costK]; positivity

namespace Checked
variable (h : v.Checked s)
include h

lemma dim : (v.u s).length = 7 := by
  have hh := h.structural
  simp only [structureTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1.1

lemma table (l : Table) (hl : l ∈ v.u s) :
    l.length ≤ 13 ∧ ∀ x ∈ l,
      edge (unit 0) 0 51 x = 0 ∧ edge (normal 0) 0 51 x = 0 := by
  have hh := h.structural
  simp only [structureTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,closed,
    beq_iff_eq] at hh
  exact hh.1.2 l hl

lemma trace : TraceZero 51 (v.u s) := fun l hl => (h.table l hl).2

lemma shape : grid.Fits (v.u s) := by
  refine ⟨by decide,fun i => ?_⟩
  cases hi : (v.u s)[i]? with
  | none => exact Nat.zero_le _
  | some l => exact (h.table l (List.mem_of_getElem? hi)).1

lemma parity {p i j : ℕ} (hp : p < 7) (hi : i < 51) (hj : j < 13)
    (hn : (-1:ℝ)^j ≠ sign s) : atRow (v.tab s p) i j = 0 := by
  have hh := h.structural
  simp only [structureTest,Bool.and_eq_true,Spectral.every_spec] at hh
  have hr := hh.2 _ hp _ hj
  have he : (-1:ℤ)^j ≠ if s then -1 else 1 := by
    unfold sign at hn
    split_ifs at hn ⊢ <;> exact_mod_cast hn
  rw [ite_eq_right he] at hr
  exact beq_iff_eq.mp (Spectral.every_spec.mp hr i hi)

set_option maxHeartbeats 500000 in
lemma limits : v.Limits s := by
  have hh := h.bounds
  simp only [sizes,Bool.and_eq_true,decide_eq_true_eq,der,cost,tail,ktot,ktail,kder,total_eq,
    Int.ofNat_eq_natCast] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hh
  rify at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [D_cast] at h₁ h₂ h₃ h₄ h₅
  constructor <;> simp only [costU,costK,D_cast,← mul_div_assoc,← sum_div,boxSize,nearSize]
  · cases s <;> norm_num at h₁ ⊢ <;> linarith only [h₁]
  · cases s <;> norm_num at h₂ ⊢ <;> linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  · linarith only [h₅]
  · cases s <;> norm_num at h₆ ⊢ <;> linarith only [h₆]
  · cases s <;> norm_num at h₇ ⊢ <;> linarith only [h₇]
  linarith only [h₈]

end Checked
end Data
end Tangential.Certificate.Chart
