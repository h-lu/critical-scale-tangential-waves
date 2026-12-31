module
public import Proofs.Floquet.Jet

/-! A classical L² twisted solution belongs to the weak form domain.
The cutoff is applied to the sum of squares, which is periodic even
when neither real coordinate has a period. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Floquet
open scoped ContDiff
variable {T β a : ℝ} {v : CField} {f g H U : Field}

namespace Floquet

lemma confined_of_bound (h : ContDiff ℝ 2 f) (hi : L2Cell (some T) f)
    (hh : IntegrableOn H (slab T))
    (hb : ∀ p, dx f p ^2 + dy f p ^2 + |p.1| * f p ^2 ≤ H p) :
    Confined (slab T) (jet f) := by
  have hx := (diff_dx h).continuous
  have hy := (diff_dy h).continuous
  refine ⟨⟨hi,(memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr ?_⟩,?_⟩
  · refine hh.mono' (hx.pow 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_trans (by linarith only [sq_nonneg (dy f p),mul_nonneg (abs_nonneg p.1) (sq_nonneg (f p))]) (hb p)
  · refine hh.mono' (hy.pow 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_trans (by linarith only [sq_nonneg (dx f p),mul_nonneg (abs_nonneg p.1) (sq_nonneg (f p))]) (hb p)
  refine hh.mono' (continuous_fst.abs.mul (h.continuous.pow 2)).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖|p.1| * f p ^2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hb p)

lemma confined_pair (ht : 0 < T) (hu : Matched U)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hi : L2Cell (some T) f) (hj : L2Cell (some T) g)
    (hp : Period (f*f+g*g) T) (he : ∀ p, lap f p = (2*U p-a)*f p)
    (hk : ∀ p, lap g p = (2*U p-a)*g p) :
    Confined (slab T) (jet f) ∧ Confined (slab T) (jet g) := by
  obtain ⟨B,hB⟩ := hu.2.2
  let P := f*f+g*g
  let G := (4*B+2*a) • P
  let H := lap P + G
  have hc : ContDiff ℝ 2 P := (hf.mul hf).add (hg.mul hg)
  have h0 : IntegrableOn P (slab T) := (hi.integrable_mul hi).add (hj.integrable_mul hj)
  have hh (p : Pt) :
      dx f p ^2+dy f p ^2+|p.1| * f p ^2 + (dx g p ^2+dy g p ^2+|p.1| * g p ^2) ≤ H p := by
    have hl : |p.1| ≤ U p+B := by linarith only [(abs_le.mp (hB p trivial)).1]
    simp only [H,G,P,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    rw [lap_add (f:=f*f) (g:=g*g) (hf.mul hf).contDiffAt (hg.mul hg).contDiffAt,
      lap_mul hf hf,lap_mul hg hg,he,hk]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (f p)),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (g p)),mul_nonneg (abs_nonneg p.1) (sq_nonneg (f p)),
      mul_nonneg (abs_nonneg p.1) (sq_nonneg (g p)),sq_nonneg (dx f p),sq_nonneg (dy f p),
      sq_nonneg (dx g p),sq_nonneg (dy g p)]
  have hI : IntegrableOn H (slab T) := lap_integrable (t:=some T) (g:=G) hc ⟨ht,hp⟩ h0
    (continuous_const.smul hc.continuous) (h0.const_mul _) (fun p => le_trans (by positivity) (hh p))
  exact ⟨confined_of_bound hf hi hI fun p => (le_add_of_nonneg_right (by positivity)).trans (hh p),
    confined_of_bound hg hj hI fun p => (le_add_of_nonneg_left (by positivity)).trans (hh p)⟩

end Floquet

lemma TwistEquation.domain (h : TwistEquation T β U a v) (ht : 0 < T) (hu : Matched U) :
    TwistDomain T β (cjet v) := by
  obtain ⟨hr,hp,hi,hf,hg⟩ := equation_iff.mp h
  have hf' : ContDiff ℝ 2 (Complex.re ∘ v) := Complex.reCLM.contDiff.comp hr
  have hg' : ContDiff ℝ 2 (Complex.im ∘ v) := Complex.imCLM.contDiff.comp hr
  have hc := confined_pair ht hu hf' hg' hi.re hi.im (dot_period hp hp) hf hg
  unfold TwistDomain
  rw [re_cjet (hr.differentiable (by decide)),im_cjet (hr.differentiable (by decide))]
  exact ⟨ht,hp,hp.dx,hp.dy,jet_weak (hf'.of_le (by decide)),jet_weak (hg'.of_le (by decide)),hc⟩

end Tangential
