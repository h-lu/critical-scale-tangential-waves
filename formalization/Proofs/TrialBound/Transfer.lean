module
public import Proofs.TrialBound.Slopes
public import Proofs.Chart.Finish

/-! Conversion of the fixed Hilbert space estimates to the half-strip normalization. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart Spectral Tangential.Small

def Profile (x : Space) (f : Field) :=
  Rep x f ∧ ∃ g : Field, Continuous g ∧ Tangential.Data.Even g ∧ mirror g ∧ f = physical 1 g

namespace Profile
variable {x y : Space} {f g : Field}

lemma strip_mem (h : Profile x f) : MemLp f 2 μstrip := on_strip h.1.mem

lemma sub (h : Profile x f) (k : Profile y g) : Profile (x-y) (f-g) := by
  obtain ⟨a,u,cu,eu,mu,rfl⟩ := h
  obtain ⟨b,v,cv,ev,mv,rfl⟩ := k
  refine ⟨a.sub b,u-v,cu.sub cv,fun i j => congrArg₂ (·-·) (eu i j) (ev i j),
    fun i j => congrArg₂ (·-·) (mu i j) (mv i j),?_⟩
  ext p
  simp only [Pi.sub_apply,physical_apply]
  split <;> simp

lemma norm_eq (h : Profile x f) : ‖x‖^2 = 4*π*Trials.N f^2 := by
  obtain ⟨a,u,cu,eu,mu,rfl⟩ := h
  rw [a.eq (placed cu),place_sq cu eu,trial_avg cu mu,tau]
  ring

lemma norm_le (h : Profile x f) : Trials.N f ≤ ‖x‖/3.51 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3.51)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h.norm_eq,mul_pow,mul_comm (4*π)]
  exact mul_le_mul_of_nonneg_left (by linarith only [pi_gt_d2]) (sq_nonneg _)

theorem speed {F : ℝ → Field} {a : ℝ → Space} {C t : ℝ}
    (h : ∀ u, Profile (a u) (F u)) (ht : t ∈ seg) (hc : 0 ≤ C)
    (hd : ∀ p, DifferentiableAt ℝ (fun u => F u p) t)
    (hl : ∀ u ∈ seg, ‖a u - a t‖ ≤ C * |u-t|) :
    MemLp (Trials.trialPrime F t) 2 μstrip ∧ Trials.N (Trials.trialPrime F t) ≤ C/3.51 := by
  refine speed_L2 ht (by positivity) (fun u => (h u).strip_mem) hd (fun u hu => ?_)
  refine ((h u).sub (h t)).norm_le.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hl u hu) (by norm_num)

end Profile

lemma W_diff (s : Bool) (f : ℕ → ℕ → ℤ) (p : Pt) :
    Differentiable ℝ (fun t => chart.W s f t p) := by
  unfold Chart.Data.W predict poly r
  fun_prop

lemma physical_diff {F : ℝ → Field} (h : ∀ p, Differentiable ℝ (fun u => F u p)) (p : Pt) :
    Differentiable ℝ (fun t => physical 1 (F t) p) := by
  simp only [physical_apply]
  by_cases hp : |p.1| ≤ 9
  · simp only [ite_eq_left hp]
    exact h _
  simp only [ite_eq_right hp]
  exact differentiable_const _

end Tangential.Certificate.TrialBound
