module
public import Proofs.Data.Slices

/-! Exact rank tests on smooth sections, Green's formula and their
quadratic expansions. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set MeasureTheory Filter
open scoped ContDiff

def dot (u v : Line) := ∫ x, u x*v x
def norm2 (u : Line) := ∫ x, u x^2
def remove (u : Line) (a : ℝ) : Line := u - a • eGauss
def removeD (d : Line) (a : ℝ) : Line := d - a • deriv eGauss

variable {u v d p q : Line}

namespace RapidLine
lemma times (h : RapidLine u) (k : RapidLine v) : Integrable (fun x => u x*v x) := (h.mul k).int
lemma square (h : RapidLine u) : Integrable (fun x => u x^2) := h.decay.sq.slice 0
lemma remove (h : RapidLine u) (a : ℝ) : RapidLine (Data.remove u a) := h.sub (e.scale _)
lemma removeD (h : RapidLine d) (a : ℝ) : RapidLine (Data.removeD d a) := h.sub (e'.scale _)
lemma mass (_h : RapidLine u) : 0 ≤ norm2 u := integral_nonneg (fun x => sq_nonneg (u x))

lemma norm_zero (h : RapidLine u) (hz : norm2 u = 0) : u = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) h.square).mp hz
  have h1 : u =ᵐ[volume] 0 := by
    filter_upwards [he] with x hx
    exact sq_eq_zero_iff.mp hx
  exact (Continuous.ae_eq_iff_eq volume h.cont continuous_zero).mp h1

lemma domain (h : RapidLine u) (k : RapidLine d) (hd : ∀ x, HasDerivAt u (d x) x) :
    LineDomain univ (u,d) := by
  have hw := h.wt k
  simp only [LineDomain,Measure.restrict_univ,integrableOn_univ]
  refine ⟨h.l2,k.l2,hw.moment,fun φ hφ hs _ => ?_⟩
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hd x) (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    ((h.cont.mul (hφ.continuous_deriv (by simp))).integrable_of_hasCompactSupport hs.deriv.mul_left)
    ((k.cont.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((h.cont.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
  rw [hh,neg_neg]

lemma proj (h : RapidLine u) (a : ℝ) :
    dot (Data.remove u a) eGauss = dot u eGauss - a := by
  unfold dot Data.remove
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,← sq]
  rw [integral_sub (h.times e) (e.square.const_mul _),integral_const_mul,Rank.e_total,mul_one]

lemma norm_sub (h : RapidLine u) (k : RapidLine v) (a : ℝ) :
    norm2 (u-a • v) = norm2 u-2*a*dot u v+a^2*norm2 v := by
  have ht : Integrable (fun x => u x^2-2*a*(u x*v x)) := h.square.sub ((h.times k).const_mul _)
  unfold norm2 dot
  rw [← integral_const_mul,← integral_sub h.square ((h.times k).const_mul _),
    ← integral_const_mul,← integral_add ht (k.square.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma proj_le (h : RapidLine u) : dot u eGauss ^ 2 ≤ norm2 u := by
  have hh := Rank.proj_le (h.wt zero)
  simpa only [Rank.proj,lineMass,Measure.restrict_univ,dot,norm2] using hh

end RapidLine

lemma dot_comm (u v : Line) : dot u v = dot v u :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_comm ..)

structure SectionEquation (p u d q : Line) : Prop where
  val : RapidLine u
  slope : RapidLine d
  second : RapidLine q
  deriv : ∀ x, HasDerivAt u (d x) x
  deriv2 : ∀ x, HasDerivAt d (p x*u x-q x) x
  bound : NormalBound (liftLine p)

namespace SectionEquation
variable (h : SectionEquation p u d q)
include h

lemma domain (a : ℝ) : LineDomain univ (remove u a, removeD d a) := by
  apply (h.val.remove a).domain (h.slope.removeD a)
  intro x
  exact (h.deriv x).sub ((Rank.e_deriv x).differentiableAt.hasDerivAt.const_smul a)

lemma ibp {v k : Line} (hv : RapidLine v) (hk : RapidLine k)
    (hd : ∀ x, HasDerivAt v (k x) x) :
    dot d k = dot q v - ∫ x, p x*u x*v x := by
  have hu : RapidLine (p*u) := ⟨h.val.decay.mul_left h.bound⟩
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => h.deriv2 x) (fun x _ => hd x) (h.slope.mul hk).int
    ((hu.sub h.second).mul hv).int (h.slope.mul hv).int
  have hi : Integrable (fun x => p x*u x*v x) := hu.times hv
  simp only [sub_mul] at hh
  rw [integral_sub hi (h.second.times hv)] at hh
  unfold dot
  linarith only [hh]

end SectionEquation
end Tangential.Data
