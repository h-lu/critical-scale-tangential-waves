module
public import Proofs.PowerWindow.Components

/-! Transport of the selected energy bounds, with polynomial iteration growth and room in the scale ratio. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

def price (ρ K : ℝ) := (1+6/ρ)*ρ*√K

def Control (g : Geometry) (ρ h T : ℝ) (f : Field) (B : ℝ) :=
  Bound (volume.restrict (region g ρ h T)) (envelope f) B

lemma price_pos (hρ : 0 < ρ) (hK : 0 < K) : 0 < price ρ K := by
  unfold price
  positivity

lemma numerical (hK : 0 < K) (hj : j ≤ n) (l : ℕ) :
    (1+6/ρ)^2 * (ρ^2*powerSize K j l) ≤ (PowerSpace.budget (price ρ K) n l)^2 := by
  have ha : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hc : cost j ≤ ((n:ℝ)+2)^2 := by
    rw [cost,sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have he : (8:ℝ)^l ≤ (3^l:ℝ)^2 := by
    rw [← pow_mul,mul_comm l, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  simp only [PowerSpace.budget,price,mul_pow,sq_sqrt hK.le,powerSize]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hc hK.le) he (by positivity) (by positivity))
    (sq_nonneg ρ)) (sq_nonneg (1+6/ρ))).trans_eq (by ring)

lemma control (P : Wall.Layer.Patch g) (hu : g.Solution h u)
    (hρ : 0 < ρ) (ht : 0 < t) (hK : 0 < K) (hw : Confining g h u k t)
    (hf : ContDiffOn ℝ ∞ f g.closed) (hj : j ≤ n)
    (hc : amount g h y Z (4^l) (PowerSelect.energy g h u k f) ≤ powerSize K j l) :
    Control g ρ h (4^l) (wave P ρ h y Z f) (PowerSpace.budget (price ρ K) n l) := by
  have b : Tube g h := ⟨P.geo,hu.1⟩
  have hi := measured_int b hρ (energy_cont (k:=k) P.geo hu hf) y Z (4^l)
  have hm := region_mem b hρ (4^l) (envelope_cont (smooth_wave P hf ρ h y Z))
  refine from_square hm (PowerSpace.budget_pos (price_pos hρ hK) _ _).le ?_
  refine (integral_mono_ae hm.integrable_sq (hi.integrable.const_mul ((1+6/ρ)^2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem region_meas] with p hp
    have ha := components P hu.1 hρ ht hw hf (region_cover y hp) Z
    have hn : 0 ≤ density g ρ h y Z u k f p :=
      le_trans (by positivity) (weighted P hu.1 hw (region_cover y hp) Z f)
    have he := pow_le_pow_left₀ (by unfold envelope; positivity) ha 2
    rw [mul_pow,sq_sqrt hn] at he
    exact he
  rw [integral_const_mul,total b hρ (energy_cont P.geo hu hf)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    (sq_nonneg _)).trans (numerical hK hj l)

end Tangential.PowerWindow
