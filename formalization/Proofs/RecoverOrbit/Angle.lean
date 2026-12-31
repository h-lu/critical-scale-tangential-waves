module
public import Proofs.RecoverOrbit.Circuit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! From Cartesian return to winding by the chord estimate on a closed half-circle. -/
@[expose] public noncomputable section
namespace Tangential.RecoverOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

open PhaseGraph

lemma chord (I α : ℝ) (hb : |β| ≤ π) :
    bound I * |β| ≤ π * ‖polar I (β+α) - polar I α‖ := by
  have he := (norm_snd_le _).trans (spin_bound (-(β/2+α)) (polar I (β+α)-polar I α))
  rw [spin_sub,spin_polar,spin_polar,show -(β/2+α)+(β+α) = β/2 by ring,
    show -(β/2+α)+α = -(β/2) by ring,Prod.snd_sub,polar,polar,Prod.smul_snd,Prod.smul_snd,
    smul_eq_mul,smul_eq_mul,Real.sin_neg,mul_neg,sub_neg_eq_add,← two_mul,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_nonneg (sqrt_nonneg _)] at he
  have ha : |β/2| ≤ π/2 := by rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; gcongr
  have ht := mul_abs_le_abs_sin ha
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),show 2/π * (|β|/2) = |β|/π by ring,
    div_le_iff₀' pi_pos] at ht
  refine (mul_le_mul_of_nonneg_left ht (sqrt_nonneg (2*I))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) pi_pos.le

lemma winding (I α t : ℝ) :
    ∃ i : ℤ, bound I * |t-tau*(i:ℝ)| ≤ π * ‖polar I (t+α) - polar I α‖ := by
  have ht : 0 < tau := by unfold tau; positivity
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico ht t (-π)
  have hb : |t-i • tau| ≤ π := abs_le.mpr ⟨hi.1,hi.2.le.trans_eq (by unfold tau; ring)⟩
  have he := chord I α hb
  rw [sub_add_eq_add_sub,(circle I).sub_zsmul_eq i,zsmul_eq_mul,mul_comm (i:ℝ)] at he
  exact ⟨i,he⟩

lemma radius (hp : 0 < P) (hh : h ∈ Ioc (0:ℝ) 1) (hi : h^P ≤ I) :
    h^P ≤ bound I := by
  have hv := Real.rpow_le_one hh.1.le hh.2 hp.le
  have hx := Real.rpow_pos_of_pos hh.1 P
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hi,hx,hv])

lemma turn (w : Selection d I₁ I₂ B) (hp : 0 < P) :
    AllOrders fun e h => ∀ u, near w h u → h^P ≤ initial w h u →
      ∃ i : ℤ, |d.approx.Dh g h (initial w h u) - tau*(i:ℝ)*h| ≤ e := by
  intro m hm
  filter_upwards [almost w (P+m+1) (by positivity),Wall.Jet.small_one,reduce π (lt_add_one (P+m))]
    with h ht hh he u hu hi
  obtain ⟨i,hi'⟩ := winding (initial w h u) (arg w h u)
    (d.approx.Dh g h (initial w h u)/h)
  refine ⟨i,?_⟩
  have hh' := hi'.trans ((mul_le_mul_of_nonneg_left (ht u hu) pi_pos.le).trans he)
  rw [Real.rpow_add hh.1] at hh'
  have hv := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (radius hp hh hi)
    (abs_nonneg _)).trans hh') (Real.rpow_pos_of_pos hh.1 P)
  rw [div_sub' hh.1.ne',abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1] at hv
  rw [mul_comm h (tau*(i:ℝ))] at hv
  exact hv.trans (mul_le_of_le_one_right (Real.rpow_pos_of_pos hh.1 m).le hh.2)

end Tangential.RecoverOrbit
