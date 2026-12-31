module
public import Proofs.Jet.Compare

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ a : ℝ} {F V R G : Family} {f : Sheet}

def Positive (δ a : ℝ) (V : Family) : Prop :=
  ∀ᶠ h in 𝓝[>] 0, On δ h (fun y z => 2*a ≤ V h y z)

def Solves (δ : ℝ) (F V R : Family) : Prop :=
  ∀ᶠ h in 𝓝[>] 0, (∀ y, ContDiff ℝ 2 (F h y)) ∧
    On δ h (fun y z => lap (F h y) z = V h y z * F h y z + R h y z)

lemma bound_boundary (hd : 0 < δ) (hF : Moderate δ F) (hf : Nice f) :
    ∃ D : ℝ, 0 < D ∧ ∃ m : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ y z, h*‖z‖ = δ → |step F f h y z| ≤ D * W z ^ m := by
  obtain ⟨C,hC,n,hb⟩ := hF.add (hf.moderate δ).neg
  refine ⟨C/δ,div_pos hC hd,n+1,?_⟩
  filter_upwards [hb,small_one] with h hb hp y z hz
  have hq := hb y z hz.le
  change |F h y z + -f y z| ≤ C * W z ^ n at hq
  rw [← sub_eq_add_neg] at hq
  rw [step_val,abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1,pow_succ]
  apply hq.trans
  have he : δ ≤ W z * h := hz.ge.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le z) hp.1.le)
  have hw := pos z
  calc
    _ = C/δ * W z ^ n * δ := by field_simp
    _ ≤ C/δ * W z ^ n * (W z*h) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

lemma step_control (hd : 0 < δ) (ha : 0 < a) (hv : Positive δ a V)
    (hF : Moderate δ F) (hf : Nice f) (hr : Moderate δ R)
    (hs : Solves δ (step F f) V R) : Moderate δ (step F f) := by
  obtain ⟨D,hD,m,hb⟩ := bound_boundary hd hF hf
  obtain ⟨E,hE,k,he⟩ := hr
  let n := m+k
  let C := max D (E/a)
  have hC : 0 < C := hD.trans_le (le_max_left ..)
  have h₁ : E ≤ a*C := (div_le_iff₀' ha).mp (le_max_right ..)
  let K := max 2 (cost n / a)
  have hK : 2 ≤ K := le_max_left ..
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hc : cost n ≤ a*K := (div_le_iff₀' ha).mp (le_max_right ..)
  refine ⟨C*(2*(K+1)^(n+2)),by positivity,2*(n+2),?_⟩
  filter_upwards [hv,hb,he,hs,small_one] with h hv hb he hs hh y z hz
  have hb' (x : Pt) (hx : h*‖x‖ = δ) : |step F f h y x| ≤ C*W x ^ n :=
    (hb y x hx).trans (mul_le_mul (le_max_left ..) (inc (Nat.le_add_right ..) _)
      (pow_nonneg (pos _).le _) hC.le)
  have he' (x : Pt) (hx : h*‖x‖ ≤ δ) :
      |lap (step F f h y) x - V h y x * step F f h y x| ≤ a*C*W x ^ n := by
    rw [hs.2 y x hx,add_sub_cancel_left]
    exact (he y x hx).trans (mul_le_mul h₁ (inc (Nat.le_add_left ..) _)
      (pow_nonneg (pos _).le _) (mul_pos ha hC).le)
  rw [mul_assoc]
  exact (shield_compare hh.1 hd ha hC hK hc (hs.1 y) (hv y) he' hb' z hz).trans
    (mul_le_mul_of_nonneg_left (shield_upper hK n z) hC.le)

end Tangential.Wall.Jet
