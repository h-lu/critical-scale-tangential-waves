module
public import Proofs.ModeChart.Slide

/-! An integrable uniform tail for the whole first jet over bounded tangential windows. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

variable (P : Layer.Patch g)

lemma price_bound (b : Bounds L) (hD : 0 < D) (A : ℝ) :
    ∃ M > 0, ∀ s, amplitude b D A s ≤ M*exp (-(b.a/2)*|s|) ∧
      4*price b D A s ≤ M*exp (-(b.a/2)*|s|) := by
  let H := exp (L*(A+D+1)+b.a*(b.B+D))
  let E := 3+b.C*(1+D)+b.K
  have ha := half_pos b.apos
  have hC := b.Cpos
  have hK := b.Kpos
  have hE : 0 < E := by unfold E; positivity
  have hH : 0 < H := exp_pos _
  refine ⟨(1+4*(E+b.C*(b.a/2)⁻¹))*H,by positivity,fun s => ?_⟩
  have h₀ : 1 ≤ exp (b.a/2*|s|) := one_le_exp (by positivity)
  have h₁ : |s| ≤ (b.a/2)⁻¹ * exp (b.a/2*|s|) := by
    rw [le_inv_mul_iff₀ ha]
    exact (lt_add_one _).le.trans (add_one_le_exp _)
  have h₂ : 3+expense b D s ≤ (E+b.C*(b.a/2)⁻¹)*exp (b.a/2*|s|) := by
    unfold expense
    have ht := mul_le_mul_of_nonneg_left h₁ hC.le
    have hu := le_mul_of_one_le_right hE.le h₀
    unfold E at *
    linarith only [hu,ht]
  have he : amplitude b D A s = H*exp (-b.a*|s|) := by
    unfold amplitude H
    rw [← exp_add]
    congr 1
    ring
  rw [show -(b.a/2)*|s| = b.a/2*|s| + -b.a*|s| by ring,exp_add]
  have hi := mul_pos hH (exp_pos (-b.a*|s|))
  rw [price,he]
  constructor
  · have ht := le_mul_of_one_le_left hi.le h₀
    have hx := mul_nonneg (show 0 ≤ 4*(E+b.C*(b.a/2)⁻¹) by positivity)
      (mul_pos (exp_pos (b.a/2*|s|)) hi).le
    linarith only [ht,hx]
  have ht := mul_le_mul_of_nonneg_right h₂ hi.le
  linarith only [ht,mul_pos (exp_pos (b.a/2*|s|)) hi]

def Guard (F : Field) (p : Pt) (M : ℝ) :=
  |F p| ≤ M ∧ |dx F p| ≤ M ∧ |dy F p| ≤ M

theorem guard (b : Bounds L) (A : ℝ) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {V f y S}, Sample g h V f b y S →
      ∀ p : Pt, |h*p.1| ≤ g.r₀/4 → |p.2| ≤ A →
        Guard (windowed P h y S f) p (M*exp (-(b.a/2)*|p.1|)) := by
  obtain ⟨D,hD,hn⟩ := near P.geo one_pos
  obtain ⟨M,hM,he⟩ := price_bound b hD A
  refine ⟨M,hM,?_⟩
  filter_upwards [hn] with h ht V f y S v p hp hy
  obtain ⟨h₁,h₂,h₃⟩ := v.jet P hD ht hp hy
  exact ⟨h₁.trans (he _).1,h₂.trans (he _).2,h₃.trans (he _).2⟩

end Tangential.ModeChart
