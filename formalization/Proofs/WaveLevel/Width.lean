module
public import Proofs.WaveLevel.Perturb

/-! Comparison with the exact frequency-dependent width in the physical phase window. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm CylPath WaveTrial WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

lemma scale (hh : 0 < h) (hi : 0 < I) :
    gapScale h I ≤ min I (h^2/I) ∧ min I (h^2/I) ≤ 4*gapScale h I := by
  rw [gapScale]
  have he : I / (1+I/h)^2 = I*h^2/(h+I)^2 := by field_simp
  rw [he]
  constructor
  · refine le_min ((div_le_iff₀ (by positivity)).mpr ?_) ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (by linarith) _) hi.le
    rw [div_le_div_iff₀ (by positivity) hi]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hi.le (show I ≤ h+I by linarith) 2) (sq_nonneg h)]
  rw [← mul_div_assoc]
  rcases le_total I h with ht|ht
  · apply (min_le_left ..).trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_pos hh hi).le (show h+I ≤ 2*h by linarith) 2) hi.le]
  apply (min_le_right ..).trans
  rw [div_le_div_iff₀ hi (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_pos hh hi).le (show h+I ≤ 2*I by linarith) 2) (sq_nonneg h)]

def width (d : Built g c A I₀) (a h I : ℝ) := (waves d).width g a h I

lemma widths (d : Built g c A I₀) (hB : 0 < B) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I ∈ Ioc 0 I₀,
      b*gapScale h I ≤ width d a h I ∧ 2*width d a h I ≤ B*gapScale h I := by
  obtain ⟨l,C,hl,hC,hh⟩ := (PhaseReference.realization d).2.2.2.2.decrease d.geo
  let a := B / (8*C)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,a*l,ha,mul_pos ha hl,?_⟩
  filter_upwards [hh,Wall.Jet.small_one] with h hf ht I hi
  have hd : deriv ((waves d).p.Dh g h) I ∈ Icc (-C) (-l) :=
    (hf 1 ⟨zero_le_one,le_rfl⟩).bound I ⟨hi.1.le,hi.2⟩
  have h₁ : l ≤ |deriv ((waves d).p.Dh g h) I| :=
    (neg_le_abs _).trans' (by linarith only [hd.2])
  have h₂ : |deriv ((waves d).p.Dh g h) I| ≤ C :=
    abs_le.mpr ⟨hd.1,by linarith only [hd.2,hl,hC]⟩
  have hg : 0 < gapScale h I := by have := hi.1; have := ht.1; unfold gapScale; positivity
  obtain ⟨h₃,h₄⟩ := scale ht.1 hi.1
  unfold width Waves.width
  refine ⟨mul_le_mul (mul_le_mul_of_nonneg_left h₁ ha.le) h₃ hg.le (by positivity),?_⟩
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ ha.le) h₄ (hg.le.trans h₃) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by unfold a; field_simp; ring)

end Tangential.WaveLevel
