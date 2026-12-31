module
public import Proofs.IndexCut.Window

/-! Cutting off both axes and retaining the exact normal and tangential gradient budgets. -/
@[expose] public noncomputable section
namespace Tangential.IndexCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends IndexDir

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y : Field} {i j m : ℕ} {C B T M K R l ε : ℝ} {χ ζ : Line}

lemma sq_shrink {p v : ℝ} (h : p^2 ≤ 1) : (p*v)^2 ≤ v^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) h

lemma test (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) : testOn (slab T) (tensor χ ζ*f) := by
  have h := tensor_test ⟨hn.reg,hn.compact⟩ ⟨ht.reg,ht.compact⟩
  refine ⟨h.1.mul hf,h.2.1.mul_right,fun p hp => ?_⟩
  by_contra he
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
  filter_upwards [(ht.off p.2 he).comp_tendsto (continuous_snd.continuousAt (x:=p))]
    with x hx
  simp [tensor,show ζ x.2 = 0 from hx]

lemma gradients (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) (x : Pt) :
    (dx (tensor χ ζ*f) x)^2 ≤ (dx f x)^2 + δ * f x ^ 2 ∧
    (dy (tensor χ ζ*f) x)^2 ≤ (dy f x)^2 + C * f x ^ 2 ∧
    (x.2 ∈ Icc l (T-l) → (dy (tensor χ ζ*f) x)^2 ≤ (dy f x)^2) := by
  have h := tensor_test ⟨hn.reg,hn.compact⟩ ⟨ht.reg,ht.compact⟩
  have hd := h.1.differentiable (by simp)
  have hF := hf.differentiable (by simp)
  have hx : dx (tensor χ ζ*f) x = ζ x.2 * (χ x.1 * dx f x + deriv χ x.1 * f x) := by
    simp only [dx_mul hd hF,dx_tensor,Pi.add_apply,Pi.mul_apply,tensor]
    ring
  have hy : dy (tensor χ ζ*f) x = χ x.1 * (ζ x.2 * dy f x + deriv ζ x.2 * f x) := by
    simp only [dy_mul hd hF,dy_tensor,Pi.add_apply,Pi.mul_apply,tensor]
    ring
  rw [hx,hy]
  refine ⟨(sq_shrink (ht.sq _)).trans (hn.cost _ _ _),
    (sq_shrink (hn.sq _)).trans (ht.cost _ _ _),fun he => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht.value (by rwa [zero_add])
  rw [h₁,h₂,one_mul,zero_mul,add_zero]
  exact sq_shrink (hn.sq _)

lemma shrink (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (f : Field) (x : Pt) : (tensor χ ζ*f) x ^ 2 ≤ f x ^ 2 := by
  rw [Pi.mul_apply,tensor,mul_assoc]
  exact (sq_shrink (hn.sq _)).trans (sq_shrink (ht.sq _))

lemma bulk (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) (hV : ∀ p, R ≤ |p.1| → 0 ≤ U p)
    (hx : x.2 ∈ Icc l (T-l)) :
    density U (jet (tensor χ ζ*f)) x ≤ density U (jet f) x + δ * f x ^ 2 := by
  obtain ⟨h₁,_,h₂⟩ := gradients hn ht hf x
  have hp : 2 * U x * ((tensor χ ζ*f) x)^2 ≤ 2 * U x * (f x)^2 := by
    rcases le_or_gt R |x.1| with h|h
    · exact mul_le_mul_of_nonneg_left (shrink hn ht _ _) (mul_nonneg (by norm_num) (hV _ h))
    have hs : x.1 ∈ Icc (-(2*R)+R) (2*R-R) :=
      ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    rw [Pi.mul_apply,tensor,(hn.value hs).1,(ht.value (by rwa [zero_add] : x.2 ∈ Icc (0+l) (T-l))).1,
      one_mul,one_mul]
  simp only [density,jet,one_mul]
  linarith only [h₁,h₂ hx,hp]

lemma edge (hn : Window (-(2*R)) (2*R) R δ χ) (ht : Window 0 T l C ζ)
    (hf : ContDiff ℝ ∞ f) (hU : -M ≤ U x) (hM : 0 ≤ M) :
    density U (jet (tensor χ ζ*f)) x ≤ density U (jet f) x +
      (C+2*M) * f x ^ 2 + δ * f x ^ 2 := by
  obtain ⟨h₁,h₂,_⟩ := gradients hn ht hf x
  have hp := mul_le_mul_of_nonneg_left (shrink hn ht f x) (show 0 ≤ U x+M by linarith)
  simp only [density,jet,one_mul]
  linarith only [h₁,h₂,hp,mul_nonneg hM (sq_nonneg ((tensor χ ζ*f) x))]

end Tangential.IndexCut
