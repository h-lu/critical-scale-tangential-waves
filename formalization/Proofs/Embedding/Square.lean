module
public import Proofs.Embedding.Product
public import Proofs.Moments.Potential

/-! Explicit square and derivative bounds in the energy and operator norms. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set Filter StripTrace
open scoped ContDiff
variable {t : Option ℝ} {f g : Field} {c : Cells} {v : Jet}

lemma Cells.Lines.v₀_gt (hc : c.Lines) : 1 < c.v₀ := by
  have hv := hc.v₀_pos
  have hh := (div_lt_iff₀ (pow_pos hv 3)).mp hc.slope_bounds.2
  by_contra! h
  linarith only [hh,pow_le_pow_left₀ hv.le h 3]

lemma Cells.Lines.unit_coercive (hc : c.Lines) (hv : CellForm t v) :
    massNorm t v.1^2 + massNorm t v.2.1^2 + massNorm t v.2.2^2 ≤
      cellQ t (liftLine c.upper) v := by
  have h := hv.pair
  rw [massNorm_sq,massNorm_sq,massNorm_sq,pair_self,pair_self,pair_self,q_eq]
  unfold sqMass
  rw [← integral_add' hv.int_mass h.1.derL2.integrable_sq,
    ← integral_add (hv.int_mass.add h.1.derL2.integrable_sq) h.2.derL2.integrable_sq]
  apply integral_mono ((hv.int_mass.add h.1.derL2.integrable_sq).add h.2.derL2.integrable_sq)
    (hv.int_density hc.1.lift)
  intro x
  have he : 1 ≤ 2*c.upper x.1 := hc.v₀_gt.le.trans
    (mul_le_mul_of_nonneg_left (hc.isUpper.minimum _) (by norm_num))
  simp only [density,liftLine,one_mul,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (v.1 x))]

namespace StripTrace
lemma mass_add (hf : IntegrableOn f (region t)) (hg : IntegrableOn g (region t)) :
    mass t (f+g) ≤ mass t f + mass t g := by
  unfold mass
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) fun x => abs_add_le _ _

lemma mass_sq (t : Option ℝ) (f : Field) : mass t (f*f) = massNorm t f^2 := by
  rw [massNorm_sq,pair]
  exact integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (mul_self_nonneg _))

lemma mass_pair (hf : L2Cell t f) (hg : L2Cell t g) :
    mass t (g*f + f*g) ≤ 2*massNorm t f*massNorm t g := by
  exact (mass_add (f := g*f) (g := f*g) (hg.integrable_mul hf) (hf.integrable_mul hg)).trans
    (by linarith only [mass_product hf hg,mass_product hg hf])

lemma length_pos (h : Allowed t f) : 0 < length t := by
  cases t
  · exact one_pos
  exact h.1

lemma fourth (hc : c.Lines) (hd : Differentiable ℝ f) (h : CellForm t (jet f)) :
    L2Cell t (f*f) ∧ massNorm t (f*f) ≤
      ((length t)⁻¹ + 2)*cellQ t (liftLine c.upper) (jet f) := by
  have hf : L2Cell t f := h.l2
  have hx : L2Cell t (dx f) := h.pair.1.derL2
  have hy : L2Cell t (dy f) := h.pair.2.derL2
  have ha : Allowed t f := h.pair.1.val
  have hk : massNorm t f^2 + massNorm t (dx f)^2 + massNorm t (dy f)^2 ≤
      cellQ t (liftLine c.upper) (jet f) := hc.unit_coercive h
  have hl := inv_pos.mpr (length_pos ha)
  obtain ⟨hi,hh⟩ := product (hd.mul hd) (ha.mul ha) (hf.integrable_mul hf)
    (by rw [dx_mul hd hd]; exact (hx.integrable_mul hf).add (hf.integrable_mul hx))
    (by rw [dy_mul hd hd]; exact (hy.integrable_mul hf).add (hf.integrable_mul hy))
  refine ⟨hi,?_⟩
  have hm := sq_nonneg (massNorm t f)
  have hj := sq_nonneg (massNorm t (dx f))
  have hn := sq_nonneg (massNorm t (dy f))
  have hp : 0 ≤ cellQ t (liftLine c.upper) (jet f) := by linarith only [hk,hm,hj,hn]
  have hp' := mul_nonneg hl.le hp
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ?_
  rw [sq (((length t)⁻¹ + 2)*_)]
  apply mul_le_mul _ _ (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)) (by positivity)
  · rw [cap,mass_sq,dy_mul hd hd]
    have he : massNorm t f ^2 ≤ cellQ t (liftLine c.upper) (jet f) := by linarith only [hk,hj,hn]
    linarith only [mul_le_mul_of_nonneg_left he hl.le,mass_pair hf hy,
      sq_nonneg (massNorm t f - massNorm t (dy f)),hk,hj,hp]
  rw [mass_sq,dx_mul hd hd]
  linarith only [mass_pair hf hx,hk,hn,hp',sq_nonneg (massNorm t f - massNorm t (dx f)),hj]

end StripTrace
end Tangential

