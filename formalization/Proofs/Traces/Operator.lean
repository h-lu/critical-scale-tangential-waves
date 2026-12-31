module
public import Proofs.Traces.Size
public import Proofs.Period.Band

/-! Exact residual on the physical strip, before the potential
replacement and integer frequency approximation. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Set Galerkin PeriodLaw Real
variable {f X Y : Field} {k T : ℝ} {V : Line}

def exactR (V : Line) (k : ℝ) (f X Y : Field) : Field :=
  fun p => π^2/81 * X p + k^2 * Y p + (2*V (9*p.1)-f p)*f p

namespace CutModes
variable (h : CutModes f X Y)
include h

lemma defect_eq (V : Line) (k : ℝ) :
    defect V (physical k f) = physical k (exactR V k f X Y) := by
  ext p
  simp only [defect,A,lap,h.xx_phys,h.yy_phys,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,Pi.mul_apply,smul_eq_mul,physical_apply,liftLine,exactR]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
    ring
  ring

lemma mass_eq (hV : IsUpper V) (hk : 0 < k) (he : k*T = tau) :
    N T (physical k f)^2 = 18*T*avg (fun x => f x^2) :=
  norm_sq h.smooth.continuous h.normal hk he (h.dom hV he).mass

end CutModes

namespace Panel
variable {v : Panel} {δ j a t : ℝ}

lemma cont (v : Panel) (f : ℕ → ℕ → ℤ) (t : ℝ) : Continuous (v.W f t) :=
  (cont_poly _ _ (fun i => (eval_enc 1 1 v.grid.m (v.u[i]?.getD []).length _ f
    (Nat.le_succ _)).continuous) t).div_const _

lemma even (v : Panel) (f : ℕ → ℕ → ℤ) (t : ℝ) : Data.Even (v.W f t) := by
  intro s z
  simp only [W,poly,Grid.coeff,Grid.row,eval]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (t^i * ·) (chunk_even _ 0 _ f s z)

def trueR (v : Panel) (V : Line) (t : ℝ) :=
  exactR V (v.k t) (v.W unit t) (v.W Certificate.normal t) (v.W angle t)

lemma trueR_cont (v : Panel) (hV : IsUpper V) (t : ℝ) : Continuous (v.trueR V t) := by
  have hf := v.cont unit t
  have hx := v.cont normal t
  have hy := v.cont angle t
  have hh := hV.continuous
  exact ((continuous_const.mul hx).add (continuous_const.mul hy)).add
    (((continuous_const.mul (hh.comp (continuous_const.mul continuous_fst))).sub hf).mul hf)

lemma trueR_even (v : Panel) (hV : IsUpper V) (t : ℝ) : Data.Even (v.trueR V t) := by
  intro s z
  simp only [trueR,exactR,v.even _ _ s z,mul_neg,hV.even]

lemma R_cont (v : Panel) (t : ℝ) : Continuous (v.R t) := by
  have hf := v.cont unit t
  have hx := v.cont normal t
  have hy := v.cont angle t
  have hh : Continuous Upper.val := continuous_iff_continuousAt.mpr fun x =>
    (Upper.val_D x).continuousAt
  exact ((continuous_const.mul hx).add (continuous_const.mul hy)).add
    (((continuous_const.mul (hh.comp continuous_fst)).sub hf).mul hf)

namespace Legal
variable (h : v.Legal δ j a)
include h

lemma modes (t : ℝ) : CutModes (v.W unit t) (v.W Certificate.normal t) (v.W angle t) :=
  ⟨predict_modes 39 4 v.u t,predict_vanish h.trace 4 t⟩

lemma estimate (ht : |t| ≤ 1) (p : Pt) : |v.W unit t p| ≤ 11/2 :=
  (predict_bound _ h.dim unit ht p).trans h.value

lemma bound (ht : |t| ≤ 1) (k : ℝ) : Uniform univ (physical k (v.W unit t)) (11/2) := by
  intro p _
  rw [physical_apply]
  split
  · exact h.estimate ht _
  norm_num

lemma exact_error (hV : IsUpper V) (ht : |t| ≤ 1) (p : Pt) (hp : p ∈ box) :
    |v.trueR V t p - v.R t p| ≤ 4/10^7 := by
  have hn : |v.W Certificate.normal t p| ≤ 10000 := (predict_bound _ h.dim _ ht _).trans h.normal
  have he := Upper.approx hV (show p.1 ∈ Icc (0:ℝ) 1 from ⟨hp.1.1.le,hp.1.2.le⟩)
  rw [abs_sub_comm] at he
  have hh : v.trueR V t p - v.R t p = (π^2/81-Q/(D:ℝ)) * v.W Certificate.normal t p +
      (V (9*p.1)-Upper.val p.1) * (2*v.W unit t p) := by
    unfold trueR exactR R
    ring
  rw [hh]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul Q_err hn (abs_nonneg _) (by norm_num))
    (mul_le_mul he (mul_le_mul_of_nonneg_left (h.estimate ht p) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity))).trans (by norm_num)

end Legal
end Panel
end Tangential.Certificate
