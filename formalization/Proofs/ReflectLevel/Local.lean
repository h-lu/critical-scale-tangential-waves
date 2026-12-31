module
public import Proofs.ReflectLevel.Compare

/-! The transfer inequalities hold locally, including transfers towards the degenerate endpoint. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

variable {X Y Z : ℝ} {ι : Type*} {L : Filter ι} {f k : ι → ℝ}

lemma tends_left (hf : Tendsto f L (𝓝 η)) :
    Tendsto (fun i => left (f i)) L (𝓝 (left η)) :=
  (tendsto_const_nhds.add hf).div_const _

lemma tends_right (hf : Tendsto f L (𝓝 η)) :
    Tendsto (fun i => right (f i)) L (𝓝 (right η)) :=
  (tendsto_const_nhds.sub hf).div_const _

lemma second (hη : η ∈ Icc (0:ℝ) 1) (hxy : X < Y)
    (hf : Tendsto f L (𝓝 η)) (hk : Tendsto k L (𝓝 η))
    (hs : ∀ᶠ i in L, f i ∈ Icc (0:ℝ) 1) (ht : η = 1 → ∀ᶠ i in L, k i = 1) :
    ∀ᶠ i in L, 0 < X → X * right (k i) ≤ Y * right (f i) := by
  rcases hη.2.eq_or_lt with he | he
  · filter_upwards [hs,ht he] with i hi hi' hx
    rw [hi',right,sub_self,zero_div,mul_zero]
    exact mul_nonneg (hx.trans hxy).le (weights hi).2
  have hp : 0 < right η := div_pos (sub_pos.mpr he) (by norm_num)
  filter_upwards [((tends_right hk).const_mul X).eventually_lt
    ((tends_right hf).const_mul Y) (mul_lt_mul_of_pos_right hxy hp)] with i hi
  exact fun _ => hi.le

lemma local_compare (hη : η ∈ Icc (0:ℝ) 1) (hK : 0 < K) (hxy : X < Y) (hyz : Y < Z)
    (hf : Tendsto f L (𝓝 η)) (hk : Tendsto k L (𝓝 η))
    (hs : ∀ᶠ i in L, f i ∈ Icc (0:ℝ) 1) (ht : η = 1 → ∀ᶠ i in L, k i = 1) :
    ∀ᶠ i in L, Compare K X Y Z (f i) (k i) := by
  have hl := (weights hη).1
  have hp := add_pos_of_pos_of_nonneg hl (mul_nonneg hK.le (weights hη).2)
  have h₁ := ((tends_left hk).const_mul X).eventually_lt
    ((tends_left hf).const_mul Y) (mul_lt_mul_of_pos_right hxy hl)
  have h₂ := second hη hxy hf hk hs ht
  have h₃ := ((tends_left hf).const_mul Y).eventually_lt
    ((tends_left hk).const_mul Z) (mul_lt_mul_of_pos_right hyz hl)
  have h₄ := (((tends_left hf).add ((tends_right hf).const_mul K)).const_mul Y).eventually_lt
    (((tends_left hk).add ((tends_right hk).const_mul K)).const_mul Z)
      (mul_lt_mul_of_pos_right hyz hp)
  filter_upwards [h₁,h₂,h₃,h₄] with i hi hj hm hn
  exact ⟨hxy,hyz,hi.le,hj,hm.le,hn.le⟩

end Tangential.ReflectLevel
