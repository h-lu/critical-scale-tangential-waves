module
public import Proofs.Rank.Decay

/-! Certificates for every node. -/
@[expose] public noncomputable section
namespace Tangential.Rank

def Down (s : Seq) (b : ℝ) (k : ℕ) :=
  fp s.y ≤ Real.exp (-b*k^2) ∧ fp s.r ≤ Real.exp (-b*(2*k+1)) ∧ fp s.c ≤ Real.exp (-2*b)
def Up (s : Seq) (b : ℝ) (k : ℕ) :=
  Real.exp (-b*k^2) ≤ fp s.y ∧ Real.exp (-b*(2*k+1)) ≤ fp s.r ∧ Real.exp (-2*b) ≤ fp s.c

lemma Down.init {a : ℕ} {b : ℝ} (h : fp a ≤ Real.exp (-b)) :
    Down (Seq.init dn a) b 0 := by
  refine ⟨by norm_num [Seq.init,fp,D],by simpa [Seq.init] using h,?_⟩
  refine (dn_le _ _).trans ((mul_self_le_mul_self (fp_nonneg a) h).trans ?_)
  rw [← Real.exp_add,show -b + -b = -2*b by ring]

lemma Up.init {a : ℕ} {b : ℝ} (h : Real.exp (-b) ≤ fp a) :
    Up (Seq.init up a) b 0 := by
  refine ⟨by norm_num [Seq.init,fp,D],by simpa [Seq.init] using h,?_⟩
  rw [show -2*b = -b + -b by ring,Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos _).le h).trans (up_ge _ _)

variable {s : Seq} {b : ℝ} {k : ℕ}
lemma Down.next (h : Down s b k) : Down (s.next dn) b (k+1) := by
  refine ⟨(dn_le _ _).trans ((mul_le_mul h.1 h.2.1 (fp_nonneg _) (Real.exp_pos _).le).trans ?_),
    (dn_le _ _).trans ((mul_le_mul h.2.1 h.2.2 (fp_nonneg _) (Real.exp_pos _).le).trans ?_),h.2.2⟩
  all_goals
    rw [← Real.exp_add]
    push_cast
    apply le_of_eq; congr 1; ring

lemma Up.next (h : Up s b k) : Up (s.next up) b (k+1) := by
  refine ⟨le_trans ?_ ((mul_le_mul h.1 h.2.1 (Real.exp_pos _).le (fp_nonneg _)).trans (up_ge _ _)),
    le_trans ?_ ((mul_le_mul h.2.1 h.2.2 (Real.exp_pos _).le (fp_nonneg _)).trans (up_ge _ _)),h.2.2⟩
  all_goals
    rw [← Real.exp_add]
    push_cast
    apply le_of_eq; congr 1; ring

def pos (j : ℕ) : ℝ := (j:ℝ)/96
def Geom.e (s : Geom) : ℝ := (s.node:ℝ)/1000000
def Input.rate (i : Input) : ℝ := (i.u:ℝ)/64
def Input.amp (i : Input) : ℝ := (i.m:ℝ)/1000000
def Input.param (i : Input) : ℝ := (i.g:ℝ)/2000

def Grid (i : Input) (s : Geom) :=
  Down s.lo (3/(5*96^2)) s.j ∧ Up s.hi (3/(5*96^2)) s.j ∧
    Up s.top (i.u/(128*96^2)) s.j

lemma start_grid (i : Input) : Grid i (start i) := by
  refine ⟨Down.init ?_,Up.init ?_,Up.init ?_⟩
  · convert low_le 3 46080 (by decide) using 2 <;> norm_num [H]
  · convert high_ge 3 46080 (by decide) using 2 <;> norm_num [H]
  · convert high_ge i.u 1179648 (by decide) using 2 <;> norm_num [H]; ring

variable {i : Input} {w : Geom}
lemma Grid.next (h : Grid i w) : Grid i w.next := ⟨h.1.next,h.2.1.next,h.2.2.next⟩

lemma Grid.estimate (h : Grid i w) :
    fp w.lo.y ≤ Egauss (pos w.j) ∧ Egauss (pos w.j) ≤ fp w.hi.y ∧
      gaussian i.rate (pos w.j) ≤ fp w.top.y := by
  have he : Egauss (pos w.j) = Real.exp (-(3/(5*96^2))*(w.j:ℝ)^2) := by
    unfold Egauss pos; congr 1; ring
  have ht : gaussian i.rate (pos w.j) = Real.exp (-((i.u:ℝ)/(128*96^2))*(w.j:ℝ)^2) := by
    unfold gaussian Input.rate pos; congr 1; ring
  rw [he,ht]
  exact ⟨h.1.1,h.2.1.1,h.2.2.1⟩

lemma Grid.approx (h : Grid i w) (hok : nodeOK w = true) :
    |Egauss (pos w.j) - w.e| ≤ 2/1000000 := by
  have he := h.estimate
  obtain ⟨h₁,h₂,_⟩ := he
  have h₃ := floor_le (P*w.lo.y) D
  rw [Nat.cast_mul] at h₃
  have h₄ : (P:ℝ)*w.hi.y ≤ ((w.node:ℝ)+2)*D := by
    exact_mod_cast of_decide_eq_true hok
  unfold Geom.e
  apply abs_le.mpr
  unfold fp at h₁ h₂
  norm_num [D,P,Geom.node] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

end Tangential.Rank
