module
public import Proofs.Data.Scalar

/-! Evolution of the scalar projections and the cone functional. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set MeasureTheory Filter Rates
open scoped ContDiff

def observe (D : Field) : Line := fun z => dot (row D z) eGauss
def Phi (D : Field) : Line := fun z => phi (row D z) (row (dy D) z)
def Phi' (D : Field) : Line := fun z => diff (row D z) (row (dy D) z) (row (dy (dy D)) z)

variable {D : Field} {ν : ℝ} {n : ℕ}

abbrev Reg (ν : ℝ) (n : ℕ) (D : Field) := Higher (Tilted ν) n (fun _ : Unit => D)

lemma observe_deriv (h : Reg ν 1 D) (z : ℝ) :
    HasDerivAt (observe D) (observe (dy D) z) z := by
  have h0 : Control ν D := Control.of_higher h
  have h1 : Control ν (dy D) := Control.of_higher (n := 0) h.2.2
  have he (F : Field) : observe F = sectionInt (liftLine eGauss * F) := by
    ext t; exact dot_comm _ _
  rw [he,he]
  apply (h0.mul_bound Rank.e_decay.bound).deriv (h1.mul_bound Rank.e_decay.bound)
  intro x y
  exact (slice_y (h.diff ()) (x,y)).const_mul (eGauss x)

lemma dot_deriv (h : Reg ν 2 D) (z : ℝ) :
    HasDerivAt (fun z => dot (row (dy D) z) (row D z))
      (norm2 (row (dy D) z)+dot (row (dy (dy D)) z) (row D z)) z := by
  have h0 : Control ν D := Control.of_higher h
  have h1 : Control ν (dy D) := Control.of_higher (n := 1) h.2.2
  have h2 : Control ν (dy (dy D)) := Control.of_higher (n := 0) h.2.2.2.2
  have ht := (h1.mul h0).deriv ((h2.mul h0).add (h1.mul h1))
    (fun s t => (slice_y (h.2.2.diff ()) (s,t)).mul (slice_y (h.diff ()) (s,t))) z
  have he : sectionInt (dy (dy D)*D + dy D*dy D) z =
      norm2 (row (dy D) z)+dot (row (dy (dy D)) z) (row D z) := by
    unfold sectionInt norm2 dot
    change (∫ s, row (dy (dy D)) z s*row D z s+row (dy D) z s*row (dy D) z s) = _
    simp only [← sq]
    rw [integral_add ((h2.slice z).times (h0.slice z)) (h1.slice z).square,add_comm]
  rw [he] at ht
  exact ht

lemma Phi_deriv (h : Reg ν 2 D) (z : ℝ) : HasDerivAt (Phi D) (Phi' D z) z := by
  have ha := ((observe_deriv (D := dy D) h.2.2 z).add
    ((observe_deriv (D := D) h.1 z).const_mul κCone)).div_const (2*κCone)
  convert (dot_deriv h z).sub ((ha.fun_pow 2).const_mul (2*κCone)) using 1
  · rfl
  simp only [Phi',diff,alpha,Pi.add_apply,observe,κCone,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma Phi_growth (h : Reg ν 2 D) :
    ∃ C : ℝ, ∀ z, Phi D z ≤ C*Real.exp ((ν+ν)*|z|) := by
  have h0 : Control ν D := Control.of_higher h
  have h1 : Control ν (dy D) := Control.of_higher (n := 1) h.2.2
  obtain ⟨C,hC⟩ := (h1.mul h0).growth
  exact ⟨C,fun z => (sub_le_self _ (by unfold κCone; positivity)).trans (hC z)⟩

lemma data_eq (D : Field) (z : ℝ) :
    sectionData D z = (observe D z,observe (dy D) z) := rfl

lemma Phi_zero (D : Field) (z : ℝ) (h : sectionData D z = 0) :
    Phi D z = dot (row (dy D) z) (row D z) := by
  rw [data_eq,Prod.mk_eq_zero] at h
  unfold observe at h
  simp [Phi,phi,alpha,h.1,h.2]

lemma observe_sub {F : Field} (h : Reg ν 1 D) (k : Reg ν 1 F) (z : ℝ) :
    sectionData (D-F) z = sectionData D z - sectionData F z := by
  have eq {u v : Field} (hu : Control ν u) (hv : Control ν v) :
      observe (u-v) z = observe u z - observe v z := by
    simp only [observe,dot,row,Pi.sub_apply,sub_mul]
    exact integral_sub ((hu.slice z).times RapidLine.e) ((hv.slice z).times RapidLine.e)
  rw [data_eq,data_eq,data_eq,dy_sub (h.diff ()) (k.diff ()),
    eq (Control.of_higher h) (Control.of_higher k),
    eq (Control.of_higher (n := 0) h.2.2) (Control.of_higher (n := 0) k.2.2)]
  rfl

end Tangential.Data
