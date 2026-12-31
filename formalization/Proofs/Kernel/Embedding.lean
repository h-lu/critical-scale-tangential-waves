module
public import Proofs.Kernel.Trace

/-! Iterating the trace bound in orthogonal directions. -/
@[expose] public noncomputable section
namespace Tangential.StripTrace
open MeasureTheory Set Filter
open scoped ContDiff
variable {t : Option ℝ} {f : Field}

def mass (t : Option ℝ) (f : Field) := ∫ p in region t, |f p|
def cap (t : Option ℝ) (f : Field) :=
  (length t)⁻¹ * mass t f + mass t (dy f)

lemma trace (hd : Differentiable ℝ f) (ha : Allowed t f)
    (hi : IntegrableOn f (region t)) (hj : IntegrableOn (dy f) (region t)) (z : ℝ) :
    Integrable (fun s => f (s,z)) ∧ (∫ s, |f (s,z)|) ≤ cap t f := by
  let μ : Measure ℝ := volume.restrict (spanZ t)
  let h : Line := fun s => (length t)⁻¹ * (∫ y, |f (s,y)| ∂μ) + ∫ y, |dy f (s,y)| ∂μ
  unfold IntegrableOn at hi hj
  rw [measure_region] at hi hj
  have hint : Integrable h := (hi.abs.integral_prod_left.const_mul _).add hj.abs.integral_prod_left
  have hb : ∀ᵐ s : ℝ, |f (s,z)| ≤ h s := by
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with s hs ht
    refine point (t := t) (f := fun y => f (s,y)) (g := fun y => dy f (s,y))
      (fun y => slice_y hd (s,y)) hs ht ?_ z
    rintro T rfl
    exact ⟨ha.1,ha.2.fiber _⟩
  have hs : Integrable (fun s => f (s,z)) :=
    hint.mono' (hd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hs,(integral_mono_ae hs.abs hint hb).trans_eq ?_⟩
  unfold cap mass
  rw [measure_region,integral_prod _ hi.abs,integral_prod _ hj.abs]
  exact (integral_add (hi.abs.integral_prod_left.const_mul _) hj.abs.integral_prod_left).trans
    (congrArg (fun b => b + ∫ s, ∫ y, |dy f (s,y)| ∂μ) (integral_const_mul _ _))

lemma bound (hd : ContDiff ℝ 2 f) (ha : Allowed t f)
    (hi : IntegrableOn f (region t)) (hx : IntegrableOn (dx f) (region t))
    (hy : IntegrableOn (dy f) (region t)) (hm : IntegrableOn (dy (dx f)) (region t))
    (p : Pt) : |f p| ≤ cap t f + cap t (dx f) := by
  have h := hd.differentiable (by decide)
  obtain ⟨h1,h2⟩ := trace h ha hi hy p.2
  obtain ⟨h3,h4⟩ := trace (diff_dx hd) ha.dx hx hm p.2
  have he := point (t := none) (f := fun s => f (s,p.2)) (g := fun s => dx f (s,p.2))
    (fun s => slice_x h (s,p.2)) h1.integrableOn h3.integrableOn (by simp) p.1
  simp only [length,spanZ,inv_one,one_mul,Measure.restrict_univ] at he
  exact he.trans (add_le_add h2 h4)

end Tangential.StripTrace

