module
public import Proofs.Layer.Model

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Model
variable {ι : Type*} (b : Model ι)

def Holds (K : Set Pt) (P : ι → Pt → Prop) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, b.h i = t → ∀ x, b.h i • x ∈ K → P i x

def Bound (F : ι → Field) :=
  ∀ K ⊆ b.O, IsCompact K → ∃ M : ℝ, 0 < M ∧ b.Holds K (fun i x => |F i x| ≤ M)

def Growth (F : ι → Field) :=
  ∀ K ⊆ b.O, IsCompact K → ∃ M : ℝ, 0 < M ∧ b.Holds K (fun i x => |F i x| ≤ M*b.W i x)

def Agree (F G : ι → Field) :=
  ∀ i x, b.h i • x ∈ b.O → F i x = G i x

variable {b} {F G : ι → Field} {K : Set Pt} {P R : ι → Pt → Prop}

lemma Holds.map (h : b.Holds K P) (he : ∀ i x, b.h i • x ∈ K → P i x → R i x) :
    b.Holds K R :=
  h.mono fun _ ht i hi x hx => he _ _ hx (ht i hi x hx)

lemma Holds.and (h : b.Holds K P) (k : b.Holds K R) :
    b.Holds K (fun i x => P i x ∧ R i x) := by
  unfold Holds at *
  filter_upwards [h,k] with t ht hk i hi x hx using ⟨ht _ hi _ hx,hk _ hi _ hx⟩

lemma Holds.univ (h : ∀ i x, b.h i • x ∈ K → P i x) : b.Holds K P :=
  Eventually.of_forall fun _ i _ => h i

lemma Bound.growth (h : b.Bound F) : b.Growth F := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  exact ⟨M,hM,h.map (fun i x _ ht => ht.trans (le_mul_of_one_le_right hM.le (b.one_le i x)))⟩

lemma Bound.add (h : b.Bound F) (k : b.Bound G) : b.Bound (F+G) := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  obtain ⟨N,hN,k⟩ := k K hs hc
  exact ⟨M+N,add_pos hM hN,(h.and k).map fun _ _ _ ht =>
    (abs_add_le ..).trans (add_le_add ht.1 ht.2)⟩

lemma Bound.mul (h : b.Bound F) (k : b.Bound G) : b.Bound (F*G) := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  obtain ⟨N,hN,k⟩ := k K hs hc
  refine ⟨M*N,mul_pos hM hN,(h.and k).map fun i x _ ht => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul ht.1 ht.2 (abs_nonneg _) hM.le

lemma Growth.add (h : b.Growth F) (k : b.Growth G) : b.Growth (F+G) := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  obtain ⟨N,hN,k⟩ := k K hs hc
  refine ⟨M+N,add_pos hM hN,(h.and k).map fun i x _ ht => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add ht.1 ht.2)

lemma Growth.sub (h : b.Growth F) (k : b.Growth G) : b.Growth (F-G) := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  obtain ⟨N,hN,k⟩ := k K hs hc
  refine ⟨M+N,add_pos hM hN,(h.and k).map fun i x _ ht => ?_⟩
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add ht.1 ht.2)

lemma Growth.mul (h : b.Growth F) (k : b.Bound G) : b.Growth (F*G) := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  obtain ⟨N,hN,k⟩ := k K hs hc
  refine ⟨M*N,mul_pos hM hN,(h.and k).map fun i x _ ht => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,mul_right_comm]
  exact mul_le_mul ht.1 ht.2 (abs_nonneg _) (mul_pos hM (b.wpos ..)).le

end Model

end Tangential.Wall.Layer
