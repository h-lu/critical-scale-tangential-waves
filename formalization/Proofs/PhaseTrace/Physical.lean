module
public import Proofs.PhaseTrace.Partial

/-! Comparing the physical upper state to the formal polynomial across the entire moving cutoff. -/
@[expose] public noncomputable section
namespace Tangential.PhaseTrace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow PhaseMetric
open Wall.Expansion hiding Growth Data

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

variable {T S : ℝ → Field} {f : Field} {δ : ℝ}

variable (d : Built g c A I)

def correction : ℝ → Profile := mask d.ξ *
  (plane d.coeff.T - plane (fun _ => term d.coeff.T 0))

lemma correction_bound : Moderate (PhaseMetric.strip I) 0 (correction d) := by
  rw [correction,mul_sub]
  have ht := d.coeff.trace
  exact (masked ht.series ht.radius d.outer I).sub
    ((mask_bound d.outer _).moderate.mul (coefficient ht.series ht.radius I 0))

lemma correction_error (n : ℕ) :
    Moderate (PhaseMetric.strip I) (n+1) (correction d - change d.coeff.T n) := by
  have ht := d.coeff.trace
  have hv := masked (ht.series.rest ht.radius (n+1)) ht.radius d.outer I
  have hh := ((powers (PhaseMetric.strip I) (n+1)).moderate.mul hv).add
    ((mask_error d.outer one_pos I (n+1)).mul (change_bound ht.series ht.radius I n))
  refine hh.congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  refine fun x _ => Eventually.of_forall fun y => ?_
  simp only [correction,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
    plane,Function.comp_apply]
  linear_combination -mask d.ξ t y * (exact_split d.coeff.T n (t:=t) ht' y)

lemma localize :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : WPoint, |√t*x.2.2.1| ≤ 2 →
      d.coeff.T t (project x) = physical g A t (project x) := by
  have hl : Tendsto (fun t : ℝ => √t*2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).mul_const 2).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [Wall.Jet.small_one,d.coeff.trace.near,
    hl.eventually (gt_mem_nhds d.coeff.trace.radius)] with t ht he hh x hx
  apply he
  change t * |x.2.2.1| < _
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx
  have hs := mul_le_mul_of_nonneg_left hx (sqrt_nonneg t)
  rw [← mul_assoc,mul_self_sqrt ht.1.le] at hs
  exact hs.trans_lt hh

lemma actual : Near (PhaseMetric.strip I) (d.approx.extendedB g c A)
    ((fun _ => top g c) + rho * correction d) := by
  filter_upwards [localize d] with t ht z hz
  filter_upwards [nearby d hz] with x hx
  have he : top g c x = twoThirds (g.slopePath x.1 x.2.1) *
      c.upper (third (g.slopePath x.1 x.2.1)*x.2.2.1) := by
    unfold top
    change PhaseScale.length g (param x) ^ 2 * _ = _
    rw [PhaseScale.square (g:=g) (p:=param x) hx.1]
    rfl
  simp only [Approximation.extendedB,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,he,rho,
    correction,mask,plane,Function.comp_apply,d.coeff.trace.start]
  change _ + x.1 * d.ξ (√t*x.2.2.1) * (_ - _) =
    _ + x.1 * (d.ξ (√t*x.2.2.1) * (d.coeff.T t (project x) - _))
  rw [mul_assoc]
  by_cases hh : |√t*x.2.2.1| ≤ 2
  · rw [ht x hh]
    rfl
  rw [PhaseSeries.vanishes d.outer (le_of_not_ge hh)]
  simp

lemma upper : Moderate (PhaseMetric.strip I) 0 (d.approx.extendedB g c A) :=
  ((leading d.geo d.act.lines I).add ((rho_bound d.geo I).moderate.mul
    (correction_bound d))).congr (actual d).symm

lemma difference (n : ℕ) :
    Moderate (PhaseMetric.strip I) (n+1) (d.approx.extendedB g c A - formalB d n) := by
  have hh := (rho_bound d.geo I).moderate.mul ((correction_error d (n+1)).lower
    (Nat.le_succ (n+1)))
  rw [zero_add,mul_sub] at hh
  rw [formalB,polynomial_state]
  refine hh.congr ?_
  filter_upwards [actual d] with t ht x hx
  filter_upwards [ht x hx] with y hy
  simp only [Pi.sub_apply,hy,Pi.add_apply,add_sub_add_left_eq_sub]

end Tangential.PhaseTrace
