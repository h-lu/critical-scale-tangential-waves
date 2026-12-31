module
public import Proofs.Moments.Positive

/-! Exact recurrences for the even derivative data at the origin. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {f g : Line}

lemma iter_line (f : Line) (n : ℕ) : radial^[n] (liftLine f) = liftLine (Gamma^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,radial_line,Function.iterate_succ_apply']

lemma EvenSmooth.mul (h : EvenSmooth f) (k : EvenSmooth g) : EvenSmooth (f*g) :=
  (show Axial (liftLine f) from h).mul k

lemma EvenSmooth.add (h : EvenSmooth f) (k : EvenSmooth g) : EvenSmooth (f+g) :=
  (show Axial (liftLine f) from h).add k

lemma EvenSmooth.gamma_d2 (h : EvenSmooth f) (n : ℕ) :
    Gamma^[n] (deriv (deriv f)) = deriv (deriv (Gamma^[n] f)) - (2*n:ℝ) • Gamma^[n+1] f := by
  have he := (show Axial (liftLine f) from h).iter_lap n
  rw [lap_line,iter_line,iter_line,lap_line,radial_line] at he
  rw [Function.iterate_succ_apply']
  exact funext fun s => congrFun he (s,0)

namespace Moments

def m (f : Line) (n : ℕ) := Gamma^[n] f 0

lemma m_zero (f : Line) : m f 0 = f 0 := rfl
lemma m_next (f : Line) (n : ℕ) : m (Gamma f) n = m f (n+1) := by
  rw [m,m,Function.iterate_succ_apply]

lemma m_d2 (h : EvenSmooth f) (n : ℕ) :
    m (deriv (deriv f)) n = -(2*n+1:ℝ) * m f (n+1) := by
  rw [m,h.gamma_d2,m,Function.iterate_succ_apply',Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Gamma,ite_true]
  ring

lemma m_x2 (n : ℕ) : m (fun s => s^2) (n+1) = if n = 0 then -2 else 0 := by
  have he := iter_line (fun s => s^2) (n+1)
  rw [show liftLine (fun s => s^2) = (fun x => x.1^2) from rfl,radial_fst_higher] at he
  exact congrFun he.symm (0,0)

lemma m_sub (h : EvenSmooth f) (k : EvenSmooth g) (n : ℕ) :
    m (f-g) n = m f n - m g n := by
  have he := (show Axial (liftLine f) from h).iter_sub (g := liftLine g) k n
  rw [← show liftLine (f-g) = liftLine f - liftLine g from rfl,
    iter_line,iter_line,iter_line] at he
  exact congrFun he (0,0)

lemma m_add (h : EvenSmooth f) (k : EvenSmooth g) (n : ℕ) :
    m (f+g) n = m f n + m g n := by
  have he := (show Axial (liftLine f) from h).iter_add (g := liftLine g) k n
  rw [← show liftLine (f+g) = liftLine f + liftLine g from rfl,
    iter_line,iter_line,iter_line] at he
  exact congrFun he (0,0)

lemma m_smul (h : EvenSmooth f) (a : ℝ) (n : ℕ) : m (a • f) n = a*m f n := by
  have he := (show Axial (liftLine f) from h).iter_smul a n
  rw [← show liftLine (a • f) = a • liftLine f from rfl,iter_line,iter_line] at he
  exact congrFun he (0,0)

lemma m_neg (h : EvenSmooth f) (n : ℕ) : m (-f) n = -m f n := by
  simpa using m_smul h (-1) n

lemma m_prod (h : EvenSmooth f) (k : EvenSmooth g) (n : ℕ) :
    m (f*g) (n+1) = m (Gamma f*g) n + m (f*Gamma g) n := by
  have he := (show Axial (liftLine f) from h).prod_succ (g := liftLine g) k n
  rw [radial_line,radial_line,← show liftLine (f*g) = liftLine f * liftLine g from rfl,
    ← show liftLine (Gamma f*g) = liftLine (Gamma f)*liftLine g from rfl,
    ← show liftLine (f*Gamma g) = liftLine f*liftLine (Gamma g) from rfl,
    iter_line,iter_line,iter_line] at he
  exact congrFun he (0,0)

lemma prod_one (h : EvenSmooth f) (k : EvenSmooth g) :
    m (f*g) 1 = m f 1*m g 0 + m f 0*m g 1 := by
  rw [m_prod h k 0]; rfl

lemma prod_two (h : EvenSmooth f) (k : EvenSmooth g) :
    m (f*g) 2 = m f 2*m g 0 + 2*m f 1*m g 1 + m f 0*m g 2 := by
  rw [m_prod h k 1,prod_one h.gamma k,prod_one h k.gamma]
  simp only [m_next,Nat.reduceAdd]
  ring

lemma prod_three (h : EvenSmooth f) (k : EvenSmooth g) :
    m (f*g) 3 = m f 3*m g 0 + 3*m f 2*m g 1 + 3*m f 1*m g 2 + m f 0*m g 3 := by
  rw [m_prod h k 2,prod_two h.gamma k,prod_two h k.gamma]
  simp only [m_next,Nat.reduceAdd]
  ring

lemma prod_four (h : EvenSmooth f) (k : EvenSmooth g) :
    m (f*g) 4 = m f 4*m g 0 + 4*m f 3*m g 1 + 6*m f 2*m g 2 +
      4*m f 1*m g 3 + m f 0*m g 4 := by
  rw [m_prod h k 3,prod_three h.gamma k,prod_three h k.gamma]
  simp only [m_next,Nat.reduceAdd]
  ring

end Moments
end Tangential

