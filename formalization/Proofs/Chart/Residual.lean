module
public import Proofs.Chart.Model

/-! Each of the fourteen coefficient functions of either residual
has a small physical norm. The scaling includes the factor ten
from the polynomial for the amplitude. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart.Data
open Real Galerkin Tangential.Small

def source (v : Data) (s : Bool) (i : ℕ) : Field := fun p =>
  10*grid.op (v.u s) v.L i p + factor s *
    con (grid.coeff (v.u false) unit p) (grid.coeff (v.u s) unit p) i +
    con (fun j => (coupling s j:ℝ))
      (con (grid.coeff (v.u true) unit p) (grid.coeff (v.u true) unit p)) i

def power (v : Data) (s : Bool) (i : ℕ) : Field :=
  (10:ℝ) • Grid.quadratic (grid.row (v.u s) unit i)

def part (v : Data) (s : Bool) (i : ℕ) : Field :=
  fun p => (v.source s i p + p.1^2*v.power s i p)/(10*(D:ℝ)^2)

lemma part_even (v : Data) (s : Bool) (i : ℕ) : Tangential.Data.Even (v.part s i) := by
  intro x z
  have he (a : Bool) (f : ℕ → ℕ → ℤ) (j : ℕ) :
      grid.row (v.u a) f j (-x,z) = grid.row (v.u a) f j (x,z) :=
    chunk_even 51 0 (v.tab a j) f x z
  have hc (a : Bool) (f : ℕ → ℕ → ℤ) :
      grid.coeff (v.u a) f (-x,z) = grid.coeff (v.u a) f (x,z) := funext (he a f)
  have hp : Grid.flat (-x,z) = Grid.flat (x,z) :=
    congrArg (fun y => 2*y + ((9*D:ℤ):ℝ)) (chunk_even 32 0 Upper.data unit x z)
  simp only [part,source,power,Grid.op,Grid.quadratic,Pi.smul_apply,he,hc,hp,neg_sq]

structure Valid (v : Data) : Prop where
  checked : ∀ s, v.Checked s
  length : v.lam.length = 7

namespace Valid
variable {v : Data} (h : v.Valid)
include h

lemma src (s : Bool) (i : ℕ) :
    Enc Grid.bits grid.stride (grid.offset+grid.offset) (grid.m+grid.m)
      (v.full s i).a (v.source s i) := by
  have hx := (h.checked false).shape.tab unit
  have hy := (h.checked true).shape.tab unit
  have hu := (h.checked s).shape
  have hh := (((hu.operator v.L i).times 10).add ((Enc.conv hx (hu.tab unit) i).times
    (factor s))).add (Enc.mix (coupling s) (Enc.conv hy hy) i)
  rw [Int.cast_ofNat] at hh
  exact hh

lemma quad (s : Bool) (i : ℕ) :
    Enc Grid.bits grid.stride (grid.offset+grid.offset) (grid.m+grid.m)
      (v.full s i).b (v.power s i) := by
  have hh := (Grid.enc_pow ((h.checked s).shape.tab unit i)).times 10
  rw [Int.cast_ofNat] at hh
  exact hh

lemma part_cont (s : Bool) (i : ℕ) : Continuous (v.part s i) :=
  ((h.src s i).continuous.add ((continuous_fst.pow 2).mul (h.quad s i).continuous)).div_const _

omit h in
private lemma test {z : Grid} {x : Triple} {C : ℤ} {a b : Field}
    (ha : Enc Grid.bits z.stride (z.offset+z.offset) (z.m+z.m) x.a a)
    (hb : Enc Grid.bits z.stride (z.offset+z.offset) (z.m+z.m) x.b b)
    (hc : x.c = .zero) (he : z.test x C = true) :
    (M:ℝ)*avg (fun p => (a p+p.1^2*b p)^2) ≤ C := by
  have hh := Triple.sound (x:=x) ha hb (h:=0) (by rw [hc]; exact Enc.zero) (C:=C) he
  simpa only [Pi.zero_apply,mul_zero,add_zero] using hh

lemma part_avg (s : Bool) (i : ℕ) (hi : i < 14) :
    avg (fun p => v.part s i p ^ 2) ≤ 1/10^18 := by
  have he := (h.checked s).err i hi
  rw [error] at he
  have hh := test (z:=grid) (x:=v.full s i) (h.src s i) (h.quad s i) rfl he
  rw [M_cast] at hh
  push_cast at hh
  rw [D_cast] at hh
  simp only [part,div_pow,D_cast]
  simp only [div_eq_inv_mul,avg_const]
  linarith only [hh]

def coeff (s : Bool) (i : ℕ) := place (h.part_cont s i)
lemma coeff_est (s : Bool) (i : ℕ) (hi : i < 14) : ‖h.coeff s i‖ ≤ 11/10^9 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [coeff,place_sq _ (v.part_even s i)]
  have hp := tau_pos
  exact (mul_le_mul_of_nonneg_left (h.part_avg s i hi) (by positivity)).trans
    (by linarith only [tau_bounds.2])

def approx (s : Bool) (t : ℝ) := series 14 (h.coeff s) t

lemma approx_le (s : Bool) {t : ℝ} (ht : t ∈ seg) : ‖h.approx s t‖ ≤ 16/10^8 := by
  exact (series_le (b:=fun _ => 11/10^9) ht (h.coeff_est s)).trans (by norm_num)

lemma approx_lip (s : Bool) {t u : ℝ} (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖h.approx s t-h.approx s u‖ ≤ 2/10^5*|t-u| := by
  refine (series_lip (b:=fun _ => 11/10^9) ht hu (h.coeff_est s)).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num [Finset.sum_range_succ]

end Valid
end Tangential.Certificate.Chart.Data
