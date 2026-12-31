module
public import Proofs.Automatic.Plant

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
structure Plateau (φ : Field) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  flat : ∀ x : Pt, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, φ z = 1

variable {φ ψ : Field} {x : Pt} {R : ℝ}

lemma initial : ∃ φ, Plateau φ := by
  obtain ⟨φ,hφ,he⟩ := cut_exists isOpen_univ (isCompact_closedBall (0:Pt) 1) (subset_univ _)
  exact ⟨φ,hφ.smooth,hφ.compact,fun x hx => he x (by rwa [Metric.mem_closedBall,dist_zero_right])⟩

lemma plant_norm (hr : 0 < R) (x z : Pt) :
    ‖R⁻¹ • (x-z)‖ = dist x z / R := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,dist_eq_norm,div_eq_inv_mul]

lemma Plateau.inside (h : Plateau φ) (hr : 0 < R) {z : Pt} (hx : dist x z ≤ R) :
    ∀ᶠ y in 𝓝 x, plant z R φ y = 1 := by
  have hc : Continuous (fun y : Pt => R⁻¹ • (y-z)) :=
    by fun_prop
  exact hc.continuousAt.tendsto.eventually (h.flat _ (by
    rwa [plant_norm hr,div_le_one hr]))

lemma Plateau.radius (h : Plateau φ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ tsupport φ, ‖x‖ ≤ R := by
  obtain ⟨C,hC⟩ := h.compact.isCompact.exists_bound_of_continuousOn continuousOn_id
  exact ⟨max 1 C,le_max_left ..,fun _ hx => (hC _ hx).trans (le_max_right ..)⟩

lemma Plateau.widen (h : Plateau φ) (hr : 1 ≤ R) : Plateau (plant 0 R φ) :=
  ⟨plant_smooth h.smooth _ _,plant_compact h.compact _ (one_pos.trans_le hr),
    fun x hx => h.inside (one_pos.trans_le hr) (by rw [dist_zero_right];exact hx.trans hr)⟩

def avg (φ ψ : Field) : Field := (1/2:ℝ) • (φ+ψ)

lemma Plateau.avg (h : Plateau φ) (k : Plateau ψ) : Plateau (Automatic.avg φ ψ) := by
  refine ⟨(h.smooth.add k.smooth).const_smul (1/2:ℝ),
    (h.compact.add k.compact).smul_left (f:=fun _ => (1/2:ℝ)),fun x hx => ?_⟩
  filter_upwards [h.flat x hx,k.flat x hx] with y hy ht
  norm_num [Automatic.avg,hy,ht]

lemma flat_grad {a : ℝ} (h : ∀ᶠ z in 𝓝 x, φ z = a) : dx φ x = 0 ∧ dy φ x = 0 := by
  have he : φ =ᶠ[𝓝 x] (fun _ => a) := h
  rw [local_dx he,local_dy he]
  simp [dx,dy]

lemma avg_energy (h : Plateau φ) (k : Plateau ψ)
    (he : ∀ x ∈ tsupport φ, ∀ᶠ z in 𝓝 x, ψ z = 1) :
    (∫ x, gradSq (avg φ ψ) x) = (1/4:ℝ) * ((∫ x, gradSq φ x) + ∫ x, gradSq ψ x) := by
  rw [← integral_add (grad_integrable h.smooth h.compact) (grad_integrable k.smooth k.compact),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hh := h.smooth.differentiable (by simp)
  have hk := k.smooth.differentiable (by simp)
  simp only [avg,gradSq,dx_smul,dy_smul,dx_add hh hk,dy_add hh hk,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  by_cases hx : x ∈ tsupport φ
  · obtain ⟨h₁,h₂⟩ := flat_grad (he x hx)
    rw [h₁,h₂]
    ring
  have hv : ∀ᶠ z in 𝓝 x, φ z = 0 :=
    ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx).mono
      fun _ ht => image_eq_zero_of_notMem_tsupport ht
  obtain ⟨h₁,h₂⟩ := flat_grad hv
  rw [h₁,h₂]
  ring

end Tangential.Wall.Automatic
