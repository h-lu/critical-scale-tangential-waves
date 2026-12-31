module
public import Proofs.Tail.Coefficient

/-! A peak of the exponentially weighted wave has a fixed normal
width. Its positive ground-state projection controls the whole peak. -/
public noncomputable section
namespace Tangential.Tail
open Set Filter MeasureTheory Real
open scoped Topology
variable {c : Cells} {W : Field} {T : ℝ}

lemma width (hc : c.Lines) : ∃ d : ℝ, 0 < d ∧
    ∀ {W M}, PositiveCell c.upper W → 0 < M → M/2 ≤ W (0,0) →
      (∀ p : Pt, W p ≤ M*exp (c.μ*|p.2|)) → ∀ s ∈ Ioc 0 d, M/4 ≤ W (s,0) := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  let K := (2*c.upper 2+B)*exp c.μ
  let D := 2*exp c.μ+K+1
  have hK : 0 < K := mul_pos (add_pos (mul_pos (by norm_num) (hc.isUpper.pos _)) hB) (exp_pos _)
  have hD : 0 < D := by unfold D; positivity
  let d := min 1 (1/4/D)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,fun {W M} hw hM h0 hu s hs => ?_⟩
  let f := M⁻¹ • W
  have hf : ContDiff ℝ 2 f := hw.1.1.const_smul M⁻¹
  have hg (x : ℝ) (hx : x ∈ Box.seg 1) : |dx f (x,0)| ≤ D := by
    have hm : Uniform (square (x,0) 1) f (exp c.μ) := by
      intro y hy
      have hy' : |y.2| ≤ 1 := by simpa only [abs_zero,zero_add] using (square_abs hy).2
      rw [show f y = M⁻¹*W y from rfl,abs_of_pos (mul_pos (by positivity) (hw.2.2 _)),
        inv_mul_le_iff₀ hM]
      refine (hu y).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hM.le)
      exact mul_le_of_le_one_right hc.mu_pos.le hy'
    refine local_dx_bound hf (exp_pos _).le hK.le hm ?_
    intro y hy
    have hy' : |y.1| ≤ 2 := by linarith only [(square_abs hy).1,Box.mem_seg.mp hx]
    have h₁ : |2*c.upper y.1-W y| ≤ 2*c.upper 2+B := abs_le.mpr (by
      constructor <;> linarith only [(hw.bound y).trans (hb _ hw),hw.2.2 y,
        hc.isUpper.pos 2,hc.isUpper.pos y.1,hc.isUpper.bound hy',hB])
    have he : lap f y = (2*c.upper y.1-W y)*f y := by
      unfold f
      rw [lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      linear_combination -M⁻¹ * hw.1.2 y
    rw [he,abs_mul]
    exact mul_le_mul h₁ (hm y hy) (abs_nonneg _) (by have := hc.isUpper.pos 2; positivity)
  have ha : |s| ≤ d := (abs_of_pos hs.1).trans_le hs.2
  have he := Box.increment (g:=fun x => f (x,0)) (p:=fun x => dx f (x,0))
    (fun x => slice_x (hf.differentiable (by decide)) (x,0)) hg (ha.trans (min_le_left ..))
  have hb' := he.trans ((le_div_iff₀ hD).mp (ha.trans (min_le_right ..)))
  have h₀ : 1/2 ≤ f (0,0) := (le_inv_mul_iff₀ hM).mpr (by linarith)
  have h₁ : 1/4 ≤ f (s,0) := by linarith only [h₀,(abs_le.mp hb').1]
  linarith only [(le_inv_mul_iff₀ hM).mp h₁]

lemma peak_charge (hc : c.Lines) : ∃ D : ℝ, 0 < D ∧
    ∀ {W M}, PositiveCell c.upper W → 0 < M → M/2 ≤ W (0,0) →
      (∀ p : Pt, W p ≤ M*exp (c.μ*|p.2|)) → M ≤ D*proj c.φplus W 0 := by
  obtain ⟨d,hd,hh⟩ := width hc
  have hp := hc.upper_mode.2.2
  have hi := intervalIntegral.integral_pos hd hc.upper_mode.1.1.continuous.continuousOn
    (fun s _ => (hp s).le) ⟨0,left_mem_Icc.mpr hd.le,hp 0⟩
  rw [intervalIntegral.integral_of_le hd.le] at hi
  refine ⟨4/(∫ s in Ioc 0 d, c.φplus s),by positivity,fun {W M} hw hM h0 hu => ?_⟩
  have hj : Integrable (fun s => W (s,0)*c.φplus s) :=
    ((hw.normal_decay hc.isUpper).prod (hc.upper_mode.1.decay hc.isUpper.confines)).slice 0
  have he := setIntegral_mono_on (((mode_int hc hc.upper_mode.1).const_mul (M/4)).integrableOn)
    hj.integrableOn (measurableSet_Ioc (a:=0) (b:=d)) (fun s hs =>
      mul_le_mul_of_nonneg_right (hh hw hM h0 hu s hs) (hp s).le)
  have hk := he.trans (setIntegral_le_integral hj (Eventually.of_forall fun s =>
    (mul_pos (hw.2.2 _) (hp s)).le))
  rw [integral_const_mul] at hk
  rw [div_mul_eq_mul_div,le_div_iff₀ hi]
  unfold proj
  linarith only [hk]

theorem wave_bound (hc : c.Lines) : ∃ D : ℝ, 0 < D ∧
    ∀ {T W}, Wave c.upper W T → ∀ p : Pt,
      shift W (T/2) p ≤ (D*proj c.φplus W (T/2))*exp (c.μ*|p.2|) := by
  obtain ⟨D,hD,hh⟩ := peak_charge hc
  refine ⟨D,hD,fun {T W} hw => ?_⟩
  let g (z : ℝ) := exp (-c.μ*|z|)*W (0,z+T/2)
  have hg : BddAbove (range g) := by
    refine ⟨supAbs univ W,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (mul_le_of_le_one_left (hw.1.2.2 _).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.mu_pos.le) (abs_nonneg _)))
      ).trans (hw.1.bound _)
  let A := ⨆ z, g z
  have hA : 0 < A := (mul_pos (exp_pos _) (hw.1.2.2 _)).trans_le (le_ciSup hg 0)
  have hm (s z : ℝ) : W (s,z+T/2) ≤ A*exp (c.μ*|z|) := by
    have hl : g z ≤ A := le_ciSup hg z
    unfold g at hl
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at hl
    exact (hw.1.le_axis hc.isUpper s _).trans hl
  obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup (half_lt_self hA)
  let M := A*exp (c.μ*|z|)
  have h0 : M/2 ≤ shift W (z+T/2) (0,0) := by
    unfold g at hz
    rw [neg_mul,exp_neg,lt_inv_mul_iff₀ (exp_pos _)] at hz
    simp only [shift,zero_add,M]
    linarith
  have hl := hh (hw.1.shift (z+T/2)) (by unfold M; positivity) h0 (fun p => by
    simp only [shift,← add_assoc,M,mul_assoc,← exp_add]
    refine (hm p.1 (p.2+z)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA.le)
    rw [← mul_add,add_comm |z|]
    exact mul_le_mul_of_nonneg_left (abs_add_le ..) hc.mu_pos.le)
  have he : proj c.φplus W (z+T/2) ≤ exp (c.μ*|z|)*proj c.φplus W (T/2) := by
    have hi := proj_growth hc hw z
    rwa [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hi
  simp only [proj,shift,zero_add,M] at hl
  have ha : A ≤ D*proj c.φplus W (T/2) := by
    apply le_of_mul_le_mul_right _ (exp_pos (c.μ*|z|))
    exact hl.trans ((mul_le_mul_of_nonneg_left he hD.le).trans_eq (by ring))
  exact fun p => (hm p.1 p.2).trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le)

end Tangential.Tail
