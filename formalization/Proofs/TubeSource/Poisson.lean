module
public import Proofs.TubeSource.Reduce

/-! Extension to the entire Neumann form space by testing the inverse on a total set. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

variable {x y z t : graph g.Ω} {i j : Jet} {s : Double}

lemma extend_test {O : Set Pt} (d : Domain O) {X₀ : graph O} {F : Wall.H O}
    (hi : ∀ z : graph O, ∀ f : Field, Rep z (jet f) → ContDiffOn ℝ ∞ f O →
      ⟪X O X₀,X O z⟫ + ⟪Y O X₀,Y O z⟫ = ⟪F,J O z⟫) :
    Poisson X₀ F := by
  let y := inverse O (F+J O X₀)
  have he : X₀ - y = 0 := by
    apply J_injective d.opened
    rw [map_zero]
    apply test_total d.opened
    intro φ
    let k := (testL φ).toLp _
    obtain ⟨u,hu,hs,_⟩ := d.inverse_smooth φ.2.1.contDiffOn (testL φ).coeFn_toLp
    have hh := hi (inverse O k) u hu (hs.mono subset_closure)
    change ⟪k,J O (X₀-y)⟫ = 0
    rw [← inverse_pair,real_inner_comm,inner_sub_left,graph_inner X₀,hh]
    unfold y
    rw [inverse_pair,inner_add_left]
    ring
  have hk := inverse_poisson (F+J O X₀)
  change Poisson y (F+J O X₀ - J O y) at hk
  rwa [← sub_eq_zero.mp he,add_sub_cancel_right] at hk

lemma tested (S : Wall.System g h u) (hx : Rep x w.1) (hz : Rep z v)
    {A : Field} (ha : ContDiffOn ℝ ∞ A g.closed)
    (he : bil S a x z = ∫ p in g.Ω, v.1 p * A p)
    {F : Wall.H g.Ω} (hf : ⇑F =ᵐ[μ g.Ω] force h (pot g h u a) A w.1.1) :
    ⟪X g.Ω x,X g.Ω z⟫ + ⟪Y g.Ω x,Y g.Ω z⟫ = ⟪F,J g.Ω z⟫ := by
  have hi : Integrable (fun p => v.1 p * A p) (μ g.Ω) :=
    hz.form.2.1.integrable_mul (S.dom.mass ha.continuousOn)
  have hj : Integrable (fun p => (g.potential h u * w.1.1) p * v.1 p) (μ g.Ω) :=
    ((Lp.memLp _).ae_eq (S.coeff hx.val)).integrable_mul hz.form.2.1
  have hk : Integrable (fun p => w.1.1 p * v.1 p) (μ g.Ω) :=
    hx.form.2.1.integrable_mul hz.form.2.1
  rw [bil_eq S hx hz] at he
  rw [inner_eq hf hz.val]
  have hp := pow_ne_zero 2 S.positive.ne'
  apply mul_left_cancel₀ hp
  rw [← integral_const_mul]
  calc
    _ = (∫ p in g.Ω, v.1 p * A p) - (∫ p in g.Ω, (g.potential h u * w.1.1) p * v.1 p) +
        a * ∫ p in g.Ω, w.1.1 p * v.1 p := by linarith only [he]
    _ = _ := by
      rw [← integral_const_mul,← integral_sub hi hj]
      erw [← integral_add (hi.sub hj) (hk.const_mul a)]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        simp only [Pi.sub_apply,force,pot,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
        field_simp [S.positive.ne']
        ring

end Tangential.TubeSource
