module
public import Proofs.ModeChart.Estimate

/-! Extracting a translated mode in Cartesian coordinates with locally convergent gradients. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

variable (P : Layer.Patch g)

def cart (P : Layer.Patch g) (h y S : ℝ) (f : Field) : Field :=
  Blowup.lens (g.γ y) h (localized P S f)

namespace Sample
variable (v : Sample g h V f b y S)
include v

lemma cart_smooth : ContDiff ℝ 2 (cart P h y S f) :=
  Blowup.lens_smooth (c2 (v.smooth P)) _ _

lemma cart_bound (hn : Near g h D K) (hp : ‖p‖ ≤ K) :
    |cart P h y S f p| ≤ amplitude b D 0 0 ∧
      |lap (cart P h y S f) p| ≤ expense b D 0 * amplitude b D 0 0 := by
  have he : chart g h (y,0) = g.γ y := by simp [chart,tube]
  have hi : dist (Blowup.move (g.γ y) h p) (chart g h (y,0)) ≤ h*K := by
    rw [he,Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos v.reg.step.pos]
    exact mul_le_mul_of_nonneg_left hp v.reg.step.pos.le
  rw [cart,Blowup.lens_lap (c2 (v.smooth P))]
  exact v.ball P hn (by simp; linarith [v.reg.step.geo.tubular.1]) (A:=0) (by simp) hi

end Sample

open Wall.Blowup

variable {H Y Z : Steps} {U W : Solutions}

def sequence (P : Layer.Patch g) (H Y Z : Steps) (U : Solutions) : Solutions :=
  fun n => cart P (H n) (Y n) (Z n) (U n)

lemma limited (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n)) :
    Limited (sequence P H Y Z U) ∧ Limited (fun n => lap (sequence P H Y Z U n)) := by
  have hs (E : Set Pt) (hE : IsCompact E) :
      ∃ D > 0, ∀ᶠ n in atTop, ∀ p ∈ E,
        |sequence P H Y Z U n p| ≤ amplitude b D 0 0 ∧
        |lap (sequence P H Y Z U n) p| ≤ expense b D 0 * amplitude b D 0 0 := by
    obtain ⟨K,hK⟩ := hE.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨D,hD,he⟩ := near P.geo (show 0 < |K|+1 by positivity)
    refine ⟨D,hD,?_⟩
    filter_upwards [hH.eventually he] with n hn p hp
    exact (v n).cart_bound P hn ((hK p hp).trans ((le_abs_self _).trans (lt_add_one _).le))
  constructor <;> intro E hE <;> obtain ⟨D,hD,he⟩ := hs E hE
  · exact ⟨_,exp_pos _,he.mono fun n hn x hx => (hn x hx).1⟩
  exact ⟨_,mul_pos (expense_pos b hD 0) (exp_pos _),he.mono fun n hn x hx => (hn x hx).2⟩

theorem compact (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, ModeCompact.First (sequence P H Y Z U ∘ φ) f := by
  obtain ⟨h₁,h₂⟩ := limited P hH v
  obtain ⟨φ,f,hφ,_,ht⟩ := Blowup.extract (fun n => (v n).cart_smooth P) h₁ h₂
  exact ⟨φ,hφ,f,ModeCompact.first (fun n => (v _).cart_smooth P)
    (h₁.subseq hφ.tendsto_atTop) (h₂.subseq hφ.tendsto_atTop) ht⟩

end Tangential.ModeChart
