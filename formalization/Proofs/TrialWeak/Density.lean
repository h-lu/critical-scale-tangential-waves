module
public import Proofs.TrialWeak.Kinetic

/-! L² convergence of finite cosine projections, with arbitrary retained modes. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Finset
open scoped RealInnerProductSpace
variable {f g : Field}

def size (f : Field) := √(M f f)
lemma size_eq (hf : Wall.L sqr f) : size f = ‖hf.toLp f‖ := by
  have hs := Wall.sq_eq hf.coeFn_toLp
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)),hs,size]
  simp only [M,J,sqMass,Pi.mul_apply,sq]

lemma size_sub (hf : Wall.L sqr f) (hg : Wall.L sqr g) :
    size (f-g) = ‖hf.toLp f - hg.toLp g‖ := by rw [size_eq (hf.sub hg),hf.toLp_sub hg]

lemma pairing_le (hf : Wall.L sqr f) (hg : Wall.L sqr g) :
    |M f g| ≤ size f * size g := by
  rw [size_eq hf,size_eq hg]
  have he : ⟪hf.toLp f,hg.toLp g⟫ = M f g := Wall.inner_eq hf.coeFn_toLp hg.coeFn_toLp
  rw [← he]
  exact abs_real_inner_le_norm _ _

lemma orthogonal (hf : Wall.L sqr f) {s t : Finset Idx} (hst : s ⊆ t) (g : Field) :
    M (proj s id g) (f-proj t id f) = 0 := by
  have hi := hf.sub (square_l2 (proj_smooth t id f).continuous)
  rw [proj,comb,M,J]
  simp only [Pi.mul_apply,Finset.sum_apply,sum_mul]
  erw [integral_finsetSum s (fun i _ =>
    ((square_l2 (cont (id i))).const_smul (coef id g i)).integrable_mul hi)]
  refine sum_eq_zero fun i his => ?_
  change M (coef id g i • e (id i)) (f-proj t id f) = 0
  have hr : InjOn (id : Idx → Idx) t := injOn_id _
  rw [M_smul,M_sym,M_sub_left hf (square_l2 (proj_smooth ..).continuous)
    (square_l2 (cont _)),M_sym f,M_sym (proj t id f),M_proj hr f (hst his),sub_self,mul_zero]

lemma best (hf : Wall.L sqr f) {s t : Finset Idx} (hst : s ⊆ t) (g : Field) :
    size (f-proj t id f) ≤ size (f-proj s id g) := by
  let p := proj t id f
  let q := proj s id g
  have hp : Wall.L sqr p := square_l2 (proj_smooth ..).continuous
  have hq : Wall.L sqr q := square_l2 (proj_smooth ..).continuous
  have he : M (q-p) (f-p) = 0 := by
    rw [M_sub_left hq hp (hf.sub hp)]
    exact sub_eq_zero.mpr ((orthogonal hf hst g).trans (orthogonal hf (le_refl t) f).symm)
  have hh := M_sub_square (hf.sub hp) (hq.sub hp)
  rw [show f-p-(q-p) = f-q by abel,M_sym (f-p) (q-p),he] at hh
  exact Real.sqrt_le_sqrt (by change M (f-p) (f-p) ≤ M (f-q) (f-q)
                              linarith only [M_pos (q-p),hh])

theorem projection_limit (hf : Wall.L sqr f) :
    Tendsto (fun t : Finset Idx => size (f-proj t id f)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨g,_,h₁,hg,hg'⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨s,hs⟩ := approx_proj hg hp
  have hfg : size (f-g) ≤ ε/3 := by
    rw [size_eq (hf.sub hg'),Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal hp.le)
  have hgs : size (g-proj s id g) ≤ ε/3 := Real.sqrt_le_iff.mpr ⟨hp.le,hs⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ size _ from Real.sqrt_nonneg _)]
  apply lt_of_le_of_lt (best hf ht g)
  have hq := square_l2 (proj_smooth s id g).continuous
  rw [size_sub hf hg'] at hfg
  rw [size_sub hg' hq] at hgs
  rw [size_sub hf hq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (hg'.toLp g) _).trans_lt (by linarith)

end Tangential.TrialWeak
