module
public import Proofs.Certificate.Model

/-! The seven terms of the cubic trial residual on an entire panel. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Finset Real

lemma Grid.coeff_cut (z : Grid) {n : ℕ} {u : Tables} (hu : u.length ≤ n) (f : ℕ → ℕ → ℤ) (x : Pt) :
    cut (z.coeff u f x) n := by
  intro i hi
  simp [coeff,row,List.getElem?_eq_none (hu.trans hi),eval,rows,re]

lemma freq_cut (a b : ℤ) : cut (fun i => (freq a b i:ℝ)) 3 := by
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  simp [freq]

namespace Panel

def k (v : Panel) (t : ℝ) :=
  ((v.hi:ℝ)+v.lo+((v.lo:ℝ)-v.hi)*t)/2000

lemma freq_eq (v : Panel) (t : ℝ) :
    poly 3 (fun i => (freq v.hi v.lo i:ℝ)) t = D*(v.k t)^2 := by
  simp only [poly,sum_range_succ,sum_range_zero,freq,k]
  norm_num [D]
  ring

def W (v : Panel) (f : ℕ → ℕ → ℤ) (t : ℝ) : Field :=
  fun x => poly 4 (v.grid.coeff v.u f x) t / D

def R (v : Panel) (t : ℝ) : Field :=
  fun x => (Q:ℝ)/D * v.W normal t x + v.k t^2 * v.W angle t x +
    (2*Upper.val x.1 - v.W unit t x)*v.W unit t x

def part (v : Panel) := v.grid.remainder v.u (freq v.hi v.lo)

lemma expand (v : Panel) (hu : v.u.length ≤ 4) (t : ℝ) (x : Pt) :
    poly 7 (fun i => v.part i x) t = (D:ℝ)^2 * v.R t x := by
  let F := v.grid.coeff v.u unit x
  let A := v.grid.coeff v.u normal x
  let B := v.grid.coeff v.u angle x
  let L := fun i => (freq v.hi v.lo i:ℝ)
  have hf : cut F 4 := v.grid.coeff_cut hu _ _
  have ha : cut A 4 := v.grid.coeff_cut hu _ _
  have hb : cut B 4 := v.grid.coeff_cut hu _ _
  have hl : cut L 3 := freq_cut _ _
  have he : (fun i => v.part i x) = fun i =>
      (Q*A i + con L B i + Grid.flat x * F i + (-1)*con F F i) +
        (x.1^2*(9*D))*F i := by
    ext i
    change _ + x.1^2 * (9*D*F i) = _
    rw [mul_assoc (x.1^2),neg_one_mul,← sub_eq_add_neg]
    rfl
  rw [he,poly_add,poly_add,poly_add,poly_add,poly_const,poly_const,poly_const,poly_const,
    poly_more ha (by decide : 4 ≤ 7),poly_more hf (by decide : 4 ≤ 7),
    poly_mul hl hb (by decide : 3+4 ≤ 7+1),poly_mul hf hf (by decide : 4+4 ≤ 7+1)]
  have hk : poly 3 L t = D*(v.k t)^2 := v.freq_eq t
  rw [hk]
  change _ = (D:ℝ)^2 * (Q/(D:ℝ) * (poly 4 A t / D) +
    v.k t^2 * (poly 4 B t / D) +
    (2*Upper.val x.1 - poly 4 F t / D)*(poly 4 F t / D))
  have hh := Grid.flat_eq x
  rw [show Grid.flat x = 2*D*Upper.val x.1 - 9*D*x.1^2 by linarith only [hh],D_cast]
  ring

end Panel
end Tangential.Certificate
