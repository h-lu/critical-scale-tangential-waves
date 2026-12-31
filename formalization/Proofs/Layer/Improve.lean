module
public import Proofs.Layer.Congr

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Model
variable {ι : Type*} {b : Model ι} {F G : ι → Field}

def op (b : Model ι) (F : ι → Field) := (fun i => lap (F i)) - b.V*F

lemma gradient (h : b.Growth F) (k : b.Growth (fun i => lap (F i)))
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) :
    b.Growth (fun i => dx (F i)) ∧ b.Growth (fun i => dy (F i)) := by
  have aux (K : Set Pt) (hs : K ⊆ b.O) (hc : IsCompact K) :
      ∃ M : ℝ, 0 < M ∧ b.Holds K (fun i x =>
        |dx (F i) x| ≤ M*b.W i x ∧ |dy (F i) x| ≤ M*b.W i x) := by
    obtain ⟨L,M,_,hM,he⟩ := local_pair h k hs hc
    refine ⟨3*M+1,by positivity,he.map fun i x _ ha => ?_⟩
    have h₁ : Uniform (square x 1) (F i) (M*b.W i x) := fun y hy => (ha y hy).2.2.1
    have h₂ : Uniform (square x 1) (lap (F i)) (M*b.W i x) := fun y hy => (ha y hy).2.2.2
    have ht := (mul_pos hM (b.wpos i x)).le
    have hh : ContDiff ℝ 2 (F i) := (hf _).of_le (by simp)
    exact ⟨(local_dx_bound hh ht ht h₁ h₂).trans (by linarith only [b.one_le i x]),
      (local_dy_bound hh ht ht h₁ h₂).trans (by linarith only [b.one_le i x])⟩
  constructor <;> intro K hs hc <;> obtain ⟨M,hM,he⟩ := aux K hs hc
  · exact ⟨M,hM,he.map fun _ _ _ ht => ht.1⟩
  exact ⟨M,hM,he.map fun _ _ _ ht => ht.2⟩

lemma improve (h : b.Growth F) (k : b.Growth (b.op F))
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) : b.Bound F := by
  intro K hs hc
  obtain ⟨L,M,hL,hM,he⟩ := local_pair h k hs hc
  let T := 2+2*b.C+2*L
  have ht : 0 < T := by have := b.cp;unfold T;positivity
  refine ⟨max (6*M) (M*T),by positivity,he.map fun i x _ ha => ?_⟩
  by_cases hv : b.W i x ≤ T
  · exact ((ha x (mem_square x zero_le_one)).2.2.1.trans
      (mul_le_mul_of_nonneg_left hv hM.le)).trans (le_max_right ..)
  have hu (y) (hy : y ∈ square x 1) : b.W i x ≤ b.V i y := by
    have hl := b.v_lower i y (ha y hy).1
    unfold T at hv
    linarith only [hl,(ha y hy).2.1,hv]
  exact (gain (b.wpos i x) hM ((hf i).of_le (by simp))
    (fun y hy => (ha y hy).2.2.1) hu (fun y hy => (ha y hy).2.2.2)).trans (le_max_left ..)

lemma q_growth (b : Model ι) : b.Growth b.Q :=
  fun _ _ _ => ⟨1,one_pos,Holds.univ (fun i x _ => by rw [one_mul,W];simp)⟩

lemma u_growth (b : Model ι) : b.Growth b.U := by
  intro K hs _
  refine ⟨b.C+1,add_pos b.cp one_pos,Holds.univ (fun i x hx => ?_)⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (b.size i x (hs hx))
  rw [abs_le,W]
  constructor <;> linarith only [h₁,h₂,abs_nonneg (b.Q i x),
    mul_nonneg b.cp.le (abs_nonneg (b.Q i x))]

lemma v_growth (b : Model ι) : b.Growth b.V := b.u_growth.add b.u_growth

lemma lap_growth (h : b.Bound F) (k : b.Growth (b.op F)) :
    b.Growth (fun i => lap (F i)) := by
  have he := k.add (b.v_growth.mul h)
  rwa [op,sub_add_cancel] at he

end Model

end Tangential.Wall.Layer
