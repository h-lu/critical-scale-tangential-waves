module
public import Proofs.Direction.Tilt

/-! A lower bound for the length of a pulse derivative, in units of its positive-mode projection. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {c : Cells} {W : Field}

lemma cauchy_section {f φ : Line} (hi : Integrable (fun s => f s * f s))
    (hj : Integrable (fun s => f s * φ s)) (hk : Integrable (fun s => φ s ^ 2))
    (hu : (∫ s, φ s ^ 2) = 1) : |∫ s, f s * φ s| ≤ √(∫ s, f s * f s) := by
  let a := ∫ s, f s * φ s
  have h := integral_mono ((hj.const_mul (2*a)).sub (hk.const_mul (a^2))) hi (by
    intro s
    dsimp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (f s - a*φ s)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hj.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,hu] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  change a^2 ≤ _
  change 2*a*a-a^2*1 ≤ _ at h
  linarith only [h]

lemma derivative_length (hc : c.Lines) (hw : PositiveCell c.upper W) (z : ℝ) :
    |D c W z| ≤ √(sectionSq (dy W) z) := by
  have hd := (hw.normals hc.isUpper).2.2.1
  have hφ := hc.upper_mode.1.decay hc.isUpper.confines
  exact cauchy_section (φ := c.φplus) (f:=fun s => dy W (s,z))
    ((hd.prod hd).slice z) ((hd.prod hφ).slice z) (hφ.sq.slice z) hc.upper_mode.2.1

lemma tail_source (hc : c.Lines) (hw : PositiveCell c.upper W) {a t : ℝ}
    (h : ∀ s, W (s,t) ≤ a) : Tail.source c.φplus W t ≤ a * P c W t := by
  have hφ := hc.upper_mode.1.decay hc.isUpper.confines
  have hd := hw.normal_decay hc.isUpper
  unfold Tail.source P Tail.proj
  rw [← integral_const_mul]
  apply integral_mono ((hd.sq.prod hφ).slice t) (((hd.prod hφ).slice t).const_mul a)
  intro s
  simp only [Pi.mul_apply,liftLine]
  rw [sq,← mul_assoc a]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h s) (hw.2.2 _).le) (hc.upper_mode.2.2 _).le

lemma far_slope (hc : c.Lines) (hw : PositiveCell c.upper W) (hd : Decays W) :
    ∃ A, ∀ z : ℝ, A ≤ z → c.μ/2 * P c W z ≤ -D c W z := by
  have hm := hc.mu_pos
  obtain ⟨A,hA⟩ := hd (c.μ^2/2) (by positivity)
  obtain ⟨hp,hq⟩ := proj_derivs hc hw
  obtain ⟨_,hb⟩ := proj_bdd hc hw (c.μ/2)
  refine ⟨A,fun z hz => ?_⟩
  have hg (t : ℝ) (ht : z ≤ t) : (c.μ/2)^2 * P c W t ≤ G c W t := by
    have he := tail_source hc hw (t:=t) (a:=c.μ^2/2) (fun s => (le_abs_self _).trans
      (hA (s,t) (hz.trans (ht.trans ((le_abs_self t).trans (snd_le_mag (s,t)))))).le)
    change _ ≤ Tail.proj _ _ _
    rw [Tail.equation hc hc.upper_mode.1 hw]
    have hp' : 0 < P c W t := Tail.proj_pos hc hw t
    unfold P at *
    linarith only [he,mul_nonneg (sq_nonneg c.μ) hp'.le]
  linarith only [slope_upper (half_pos hm) hp hq hb hg]

lemma far_length (hc : c.Lines) (hw : PositiveCell c.upper W) (hd : Decays W) (he : EvenZ W) :
    ∃ A, ∀ z : ℝ, A ≤ |z| → c.μ/2 * P c W z ≤ √(sectionSq (dy W) z) := by
  obtain ⟨A,ha⟩ := far_slope hc hw hd
  refine ⟨A,fun z hz => le_trans ?_ (derivative_length hc hw z)⟩
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    exact (ha z hz).trans (neg_le_abs _)
  rw [abs_of_nonpos h] at hz
  have hh := ha (-z) hz
  rw [proj_even c he,proj_odd c he (hw.1.1.differentiable (by decide)),neg_neg] at hh
  exact hh.trans (le_abs_self _)

end Tangential.Deformation

