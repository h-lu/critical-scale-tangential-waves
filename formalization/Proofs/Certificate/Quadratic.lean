module
public import Proofs.Certificate.Sound
public import Proofs.Certificate.Square

/-! A successful integer comparison gives a genuine upper bound on
a nonnegative integral over the whole two-dimensional box. -/
public noncomputable section
namespace Tangential.Certificate

private def mulPow (r : ℕ) (f : Field) : Field := fun p => p.1^(2*r)*f p
private lemma contPow (r : ℕ) {f : Field} (hf : Continuous f) :
    Continuous (mulPow r f) := (continuous_fst.pow _).mul hf

theorem Triple.sound {b s n m : ℕ} {x : Triple} {f g h : Field} {C : ℤ}
    (hf : Enc b s n m x.a f) (hg : Enc b s n m x.b g) (hh : Enc b s n m x.c h)
    (hv : x.check b s n m C = true) :
    (M:ℝ)*avg (fun p => (f p + p.1^2*g p + p.1^4*h p)^2) ≤ C := by
  simp only [check,valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,hc⟩ := hv
  have e₀ := hf.mul hf
  have e₁ := (hf.mul hg).times 2
  have e₂ := (hg.mul hg).add ((hf.mul hh).times 2)
  have e₃ := (hg.mul hh).times 2
  have e₄ := hh.mul hh
  have c₀ := contPow 0 e₀.continuous
  have c₁ := contPow 1 e₁.continuous
  have c₂ := contPow 2 e₂.continuous
  have c₃ := contPow 3 e₃.continuous
  have c₄ := contPow 4 e₄.continuous
  have he : (fun p : Pt => (f p + p.1^2*g p + p.1^4*h p)^2) =
      mulPow 0 (f*f) + mulPow 1 (((2:ℤ):ℝ) • (f*g)) +
      mulPow 2 (g*g+(((2:ℤ):ℝ) • (f*h))) + mulPow 3 (((2:ℤ):ℝ) • (g*h)) +
      mulPow 4 (h*h) := by
    ext p
    simp only [mulPow,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Int.cast_ofNat]
    ring
  rw [he,avg_add (((c₀.add c₁).add c₂).add c₃) c₄,avg_add ((c₀.add c₁).add c₂) c₃,
    avg_add (c₀.add c₁) c₂,avg_add c₀ c₁]
  simp only [mul_add]
  refine le_trans ?_ (Int.cast_le.mpr hc)
  simp only [cost,Int.cast_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (e₀.upper h₀) (e₁.upper h₁))
    (e₂.upper h₂)) (e₃.upper h₃)) (e₄.upper h₄)

end Tangential.Certificate
