module
public import Proofs.TubeLap.Action
public import Proofs.Normal.Commute

/-! The polarized Neumann form with the eigenvalue subtracted. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

def pot (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) : Field :=
  fun x => g.potential h u x - a

def power (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) (v : Jet) :=
  g.Q h u v - a * g.mass v

def eval (g : Geometry) (h : ℝ) (V f φ : Field) := ∫ x in g.Ω, f x * op h V φ x

lemma regular (hg : g.Admissible) (hu : g.Solution h u) (a : ℝ) :
    ContDiffOn ℝ ∞ (pot g h u a) g.Ω :=
  ((hu.potential_smooth hg).mono subset_closure).sub contDiffOn_const

lemma power_id (S : Wall.System g h u) {x : graph g.Ω} (hx : Rep x v) (a : ℝ) :
    power g h u a v = S.B x x - (a+S.offset)*⟪J g.Ω x,J g.Ω x⟫ := by
  have he : ‖J g.Ω x‖^2 = g.mass v := hx.mass
  rw [S.diagonal hx,real_inner_self_eq_norm_sq,he,power]
  ring

lemma polar (S : Wall.System g h u) {x y : graph g.Ω} {t : Jet}
    (hx : Rep x v) (hy : Rep y t) (a : ℝ) :
    power g h u a (t+v) = power g h u a t + power g h u a v +
      2*(S.B x y-(a+S.offset)*⟪J g.Ω x,J g.Ω y⟫) := by
  rw [power_id S (hy.add hx),power_id S hy,power_id S hx]
  simp only [map_add,add_apply,inner_add_left,inner_add_right]
  rw [S.symm y x,real_inner_comm (J g.Ω y) (J g.Ω x)]
  ring

lemma lap_int (hv : L g.Ω f) (ht : testOn g.Ω φ) :
    Integrable (fun p => f p * lap φ p) (μ g.Ω) := by
  have hx : L g.Ω (dx (dx φ)) := testX ⟨_,Flat.test_dx ht⟩
  have hy : L g.Ω (dy (dy φ)) := testY ⟨_,Flat.test_dy ht⟩
  exact hv.integrable_mul (hx.add hy)

lemma grad_test {x y : graph g.Ω} (hx : Rep x v) (hy : Rep y (jet φ))
    (ht : testOn g.Ω φ) :
    ⟪X g.Ω x,X g.Ω y⟫ + ⟪Y g.Ω x,Y g.Ω y⟫ = -(∫ p in g.Ω, v.1 p * lap φ p) := by
  have hf := hx.form.1
  have h₁ : L g.Ω (dx (dx φ)) := testX ⟨_,Flat.test_dx ht⟩
  have h₂ : L g.Ω (dy (dy φ)) := testY ⟨_,Flat.test_dy ht⟩
  have hi : Integrable (fun p => v.1 p * dx (dx φ) p) (μ g.Ω) := hx.form.2.1.integrable_mul h₁
  have hj : Integrable (fun p => v.1 p * dy (dy φ) p) (μ g.Ω) := hx.form.2.1.integrable_mul h₂
  rw [inner_eq hx.x hy.x,inner_eq hx.y hy.y]
  change (∫ p in g.Ω, v.2.1 p * dx φ p) + (∫ p in g.Ω, v.2.2 p * dy φ p) = _
  rw [(hf.2.2.2 _ (Flat.test_dx ht)).1,(hf.2.2.2 _ (Flat.test_dy ht)).2,
    ← neg_add,← integral_add hi hj]
  simp only [lap,Pi.add_apply,mul_add]

end Tangential.TubeWeak
