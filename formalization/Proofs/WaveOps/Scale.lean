module
public import Proofs.WaveOps.Inverse

/-! A common polynomial bound for all coefficients in the bordered estimate. -/
@[expose] public noncomputable section
namespace Tangential.WaveOps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi WaveBorder

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {U : Wall.System g h u} {X Y : graph g.Ω}
  {R F G E : H g.Ω} {γ ε l α β C D K B : ℝ} {i j : ℕ}


open CylPath WaveTrial

lemma multiplier (U : Wall.System g h u) (hk : ∀ x ∈ g.closed, |g.potential h u x| ≤ K)
    (Y : graph g.Ω) : ‖Wall.mult U.w (J g.Ω Y)‖ ≤ K * ‖J g.Ω Y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [U.coeff (v:=J g.Ω Y) EventuallyEq.rfl,
    ae_restrict_mem U.dom.opened.measurableSet] with x hx hs
  rw [hx,Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk x (subset_closure hs)) (norm_nonneg _)

def power (P : ℝ) := P+2+1
def size (P h : ℝ) := (h^(power P))⁻¹

lemma power_pos (hP : 0 < P) : 0 < power P := by unfold power; positivity

lemma size_pos (P : ℝ) (hh : 0 < h) : 0 < size P h := by unfold size; positivity

lemma size_le (P : ℝ) (hh : 0 < h) (ha : h^(power P) ≤ a) :
    1 ≤ size P h * a := by
  rw [size,← div_eq_inv_mul,one_le_div (Real.rpow_pos_of_pos hh _)]
  exact ha

lemma power_sq (hP : 0 < P) (hh : h ∈ Ioc (0:ℝ) 1) : h^(power P) ≤ h^2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by unfold power; linarith)

lemma one_size (hP : 0 < P) (hh : h ∈ Ioc (0:ℝ) 1) : 1 ≤ size P h := by
  simpa only [mul_one] using size_le P hh.1
    (Real.rpow_le_one hh.1.le hh.2 (power_pos hP).le)

lemma potential_size (hP : 0 < P) (hh : h ∈ Ioc (0:ℝ) 1) (ht : C*h ≤ 1)
    (hC : 0 < C) (hv : Guard d h I δ C) :
    ∀ x ∈ g.closed, |potential d h I δ x| ≤ size P h := by
  have hk := size_pos P hh.1
  have hl := size_le P hh.1 (power_sq hP hh)
  have hu : C/h ≤ size P h := by
    rw [div_le_iff₀ hh.1]
    apply le_of_mul_le_mul_right _ hh.1
    linarith only [ht,hl]
  intro x hx
  obtain ⟨hp,hq⟩ := hv.size x hx
  exact abs_le.mpr ⟨(neg_le_neg ((le_div_self hC.le hh.1 hh.2).trans hu)).trans hp,hq.trans hu⟩

lemma mass_size (hP : 0 < P) (hh : h ∈ Ioc (0:ℝ) 1) (ha : h ≤ a)
    (hm : a*h ≤ sqMass g.Ω f) (hx : Rep X (jet f)) :
    1 ≤ size P h * ‖J g.Ω X‖ := by
  have he := hx.mass
  change ‖J g.Ω X‖^2 = sqMass g.Ω f at he
  apply size_le P hh.1
  refine (power_sq hP hh).trans ((pow_le_of_le_one hh.1.le hh.2 (by decide : 2 ≠ 0)).trans ?_)
  exact le_of_sq_le_sq (by rw [he,sq]; exact (mul_le_mul_of_nonneg_right ha hh.1.le).trans hm)
    (norm_nonneg _)

end Tangential.WaveOps
