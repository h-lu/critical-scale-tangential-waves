module
public import Proofs.Quantization.Band
public import Proofs.Quantization.Reference

/-! Winding, phase index and exclusion of subcritical layers. -/
@[expose] public noncomputable section
namespace Tangential.Waves
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Quantized Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

variable {A : ℝ → Field} {n : ℕ} {δ I : ℝ}

lemma PhaseWindow.index (hp : b.PhaseWindow g A a h n I δ) (hn : 1 ≤ n) :
    ∃ i : ℕ, g.Index h (b.u A h n I δ) i ∧ |(i:ℝ) - 2*n| ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,hn₁,hp₁,hz₁⟩ := hp
  rcases lt_trichotomy (b.phaseLevel g A h n I δ) 0 with hl | he | hr
  · exact ⟨2*n,(hn₁ hl).1,by push_cast; norm_num⟩
  · refine ⟨2*n-1,(hz₁ he).1,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_one]
  · refine ⟨2*n-1,(hp₁ hr).1,?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_one]

lemma index_bound (hh : 0 < h) (hh' : |b.p.Dh g h 0 - g.D c| ≤ C*h)
    {i : ℕ} (hi : |(i:ℝ) - 2*n| ≤ 1) :
    |g.D c / (π*h) - i - b.p.d g h n / (π*h)| ≤ C/π + 1 := by
  have he : g.D c / (π*h) - i - b.p.d g h n / (π*h) =
      (g.D c - b.p.Dh g h 0)/(π*h) - (i - 2*(n:ℝ)) := by
    unfold Approximation.d tau
    field_simp
    ring
  rw [he]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ hi
  rw [abs_div,abs_sub_comm,abs_of_pos (mul_pos pi_pos hh)]
  exact (div_le_div_of_nonneg_right hh' (mul_pos pi_pos hh).le).trans_eq
    (mul_div_mul_right _ _ hh.ne')

lemma exclude_layer (hg : g.Admissible) (ha : 0 < a)
    (B : ℝ) (M : ℕ) {θ : ℝ} (ht : θ < 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : Field,
      (∃ y, a ≤ |deriv (g.trace (u-g.m)) y|) → ¬ g.Layer h u B M θ := by
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), B * t^(1-θ) < a := by
    have hlim := (tendsto_power (sub_pos.mpr ht)).const_mul B
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds ha)
  filter_upwards [hs] with h hh u hu hl
  obtain ⟨y,hy⟩ := hu
  have hM := hl.2.1
  have hr : |(0:ℝ)| < g.r₀ := by simpa using hg.tubular.1
  have hb := hl.2.2.2.1 1 (by omega) y 0 hr
  simp only [iteratedDeriv_one,Nat.cast_one,mul_one,Geometry.tube,zero_smul,add_zero] at hb
  exact hh.not_ge (hy.trans hb)

end Tangential.Waves
