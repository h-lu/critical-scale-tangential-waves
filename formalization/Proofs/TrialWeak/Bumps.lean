module
public import Proofs.TrialWeak.Lift

/-! Two compactly supported test functions strictly inside the half-line. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Metric

def sample (a : ℝ) : ContDiffBump a := ⟨1/2,1,by norm_num,by norm_num⟩
def pair (f : Line) : LineJet := (f,deriv f)
def cost (V : Line) (u : LineJet) (s : ℝ) := u.2 s ^ 2 + V s * u.1 s ^ 2

structure Test (f : Line) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f g V : Line}

lemma sample_test (a : ℝ) : Test (sample a) :=
  ⟨(sample a).contDiff,(sample a).hasCompactSupport⟩

lemma sample_supp (a : ℝ) : tsupport (sample a) = Icc (a-1) (a+1) := by
  rw [ContDiffBump.tsupport_eq,Real.closedBall_eq_Icc]
  rfl

lemma Test.domain (h : Test f) : LineDomain ray (pair f) := by
  have hc := h.smooth.continuous
  have hd := h.smooth.continuous_deriv (by simp)
  have hs := h.compact
  have ht : HasCompactSupport (fun s => |s| * f s^2) := by
    simp only [sq]
    exact hs.mul_right.mul_left
  refine ⟨(hc.memLp_of_hasCompactSupport hs).restrict _,
    (hd.memLp_of_hasCompactSupport hs.deriv).restrict _,
    ((continuous_id.abs.mul (hc.pow 2)).integrable_of_hasCompactSupport ht).integrableOn,
    fun φ hφ hp hz => ?_⟩
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (h.smooth.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    ((hc.mul (hφ.continuous_deriv (by simp))).integrable_of_hasCompactSupport hp.deriv.mul_left)
    ((hd.mul hφ.continuous).integrable_of_hasCompactSupport hp.mul_left)
    ((hc.mul hφ.continuous).integrable_of_hasCompactSupport hp.mul_left)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from mt (@hz x) hx),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (deriv φ) from
        fun he => hx (hz (tsupport_deriv_subset he))),mul_zero])]
  exact (neg_eq_iff_eq_neg.mp hh.symm)

lemma Test.cost_int (h : Test f) (hv : Continuous V) : IntegrableOn (cost V (pair f)) ray := by
  have hd := h.smooth.continuous_deriv (by simp)
  have hs := h.compact
  have hi : HasCompactSupport (cost V (pair f)) := by
    change HasCompactSupport (fun x => deriv f x^2 + V x * f x^2)
    simp only [sq]
    change HasCompactSupport (deriv f * deriv f + V * (f * f))
    exact (hs.deriv.mul_right).add (hs.mul_right.mul_left)
  exact (((hd.pow 2).add (hv.mul (h.smooth.continuous.pow 2))).integrable_of_hasCompactSupport
    hi).integrableOn

lemma Test.combo (hf : Test f) (hg : Test g) (x y : ℝ) :
    LineDomain ray (x • pair f + y • pair g) := by
  have ht : Test (x • f + y • g) :=
    ⟨(hf.smooth.const_smul x).add (hg.smooth.const_smul y),
      (hf.compact.smul_left (f:=fun _ => x)).add (hg.compact.smul_left (f:=fun _ => y))⟩
  have he : pair (x • f + y • g) = x • pair f + y • pair g := by
    refine Prod.ext rfl ?_
    change deriv (x • f + y • g) = x • deriv f + y • deriv g
    ext s
    exact (((hf.smooth.differentiable (by simp) s).hasDerivAt.const_smul x).add
      ((hg.smooth.differentiable (by simp) s).hasDerivAt.const_smul y)).deriv
  rw [← he]
  exact ht.domain

lemma sample_pos {a : ℝ} (ha : 1 < a) : 0 < lineMass ray (pair (sample a)) := by
  have h := sample_test a
  have hp : HasCompactSupport (fun t => sample a t ^ 2) := by
    simp only [sq]
    exact h.compact.mul_right
  change 0 < ∫ t in ray, sample a t ^ 2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hn : x ∉ tsupport (sample a) := by
      rw [sample_supp]
      exact fun h => hx (lt_of_lt_of_le (sub_pos.mpr ha) h.1)
    rw [image_eq_zero_of_notMem_tsupport hn];norm_num)]
  refine (h.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hp
    (fun t => sq_nonneg _) (x:=a) ?_
  rw [(sample a).one_of_mem_closedBall (mem_closedBall_self (sample a).rIn_pos.le)]
  norm_num

end Tangential.TrialWeak
