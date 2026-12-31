module
public import Proofs.CapDrift.Variation

/-! Pointwise forcing bounds and the integral estimate with a fixed coefficient for the quadratic term. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

lemma error_est (d : Built g c A I₀) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ∀ s, |error d h p s| ≤ C*h^n := by
  obtain ⟨C,hC,hb⟩ := (PhaseDefect.force d n).base 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he p hp s
  simpa only [PhaseBound.weight,zero_mul,exp_zero,one_mul] using!
    he (p.1,p.2.1,s,p.2.2) hp

lemma errorD_est (d : Built g c A I₀) (q : Point) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ∀ s, |errorD d h p q s| ≤ C*h^n*weight s := by
  obtain ⟨C,hC,hb⟩ := ((PhaseDefect.force d n).next (insert q)).base (-1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he p hp s
  rw [mul_right_comm]
  exact (he (p.1,p.2.1,s,p.2.2) hp).trans_eq (mul_assoc C (weight s) (h^n)).symm

lemma column_est (d : Built g c A I₀) (q : Point) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ zone I₀, ∀ s,
      |(column d h p q).1 s| ≤ C*weight s := by
  simpa only [pow_zero,mul_one] using! rapid ((position d).next q)

lemma forcing_est (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, CapField.Bounded g A B h f → ∀ t Z,
      action Z ≤ I₀ → ∀ η s, |(gap d h f t Z).1 s| ≤ η →
        |forcing d h f t Z s| ≤ C*h^n + 2*η^2 := by
  obtain ⟨D,hD,hd⟩ := CapField.residual_bound d hl hb n
  obtain ⟨K,hK,hk⟩ := error_est d n
  refine ⟨K+D,by positivity,?_⟩
  filter_upwards [hd,hk,CapField.moderate d] with h he ht hm f hf t Z hz η s hs
  rw [forcing,add_mul]
  have hp : base h t Z ∈ zone I₀ := in_zone (h*t) hz
  apply (abs_sub ..).trans
  refine add_le_add ((abs_sub ..).trans (add_le_add (ht _ hp s) (he f hf _))) ?_
  rw [abs_mul,abs_pow]
  have hM : |metric d h (base h t Z) s| ≤ 2 := abs_le.mpr
    ⟨le_trans (by norm_num) (hm (t,s)).1.1,(hm (t,s)).1.2⟩
  exact mul_le_mul hM (pow_le_pow_left₀ (abs_nonneg _) hs _) (sq_nonneg _) zero_le_two

lemma weighted_sum {f : Line} (hc : 0 ≤ C) (hf : ∀ s, |f s| ≤ C*weight s) :
    |∫ s, f s| ≤ C * CylSize.volumeFactor := by
  have hu := norm_integral_le_of_norm_le (f:=f) (CylSize.env_int.const_mul C)
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hf s)
  rw [Real.norm_eq_abs,integral_const_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (lt_add_one _).le hc)

lemma source_est (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (q : Point) :
    ∃ D > 0, ∀ n : ℕ, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, CapField.Bounded g A B h f →
      ∀ t Z, action Z ≤ I₀ → ∀ η ≤ 1, (∀ s, |(gap d h f t Z).1 s| ≤ η) →
        |∫ s, source d h f t Z q s| ≤ D*η^2 + K*h^n := by
  obtain ⟨L,hL,hl'⟩ := column_est d q
  have hv := CylSize.factor_pos
  refine ⟨2*L*CylSize.volumeFactor,by positivity,fun n => ?_⟩
  obtain ⟨E,hE,he⟩ := forcing_est d hl hb n
  obtain ⟨K,hK,hk⟩ := errorD_est d q n
  refine ⟨(L*E+K)*CylSize.volumeFactor,by positivity,?_⟩
  filter_upwards [he,hk,hl',d.valid] with h he hk ht hh f hf t Z hz η hη hs
  have hp : base h t Z ∈ zone I₀ := in_zone (h*t) hz
  have hh' := hh.1
  apply le_trans _ (show (L*(E*h^n+2*η^2)+K*h^n)*CylSize.volumeFactor = _ by ring).le
  apply weighted_sum (by positivity)
  intro s
  rw [source,add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,mul_right_comm L]
  refine add_le_add (mul_le_mul (ht _ hp s) (he f hf t Z hz η s (hs s)) (abs_nonneg _)
    ((abs_nonneg _).trans (ht _ hp s))) ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) ((hs s).trans hη)).trans (hk _ hp s)

end Tangential.CapDrift
