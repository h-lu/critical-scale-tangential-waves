module
public import Proofs.Rectangle.Form

/-! Unnormalized real Neumann modes. The inverse squared masses
are precisely the integer multiplicities used in the matrix test. -/
@[expose] public noncomputable section
namespace Tangential.Rect
open Real Set MeasureTheory

abbrev Idx := ℕ × ℕ
def mult (i : ℕ) : ℕ := if i = 0 then 1 else 2
def wt (a : Idx) := mult a.1 * mult a.2
def diff (i j : ℕ) := i-j+(j-i)

def C (i : ℕ) (x : ℝ) := cos (i*(π*x))
def e (a : Idx) : Field := fun p => C a.1 p.1 * C a.2 p.2
def val (k : ℝ) (a : Idx) := (a.1:ℝ)^2*π^2/81 + (a.2:ℝ)^2*k^2

lemma smooth (a : Idx) : ContDiff ℝ 2 (e a) := by unfold e C; fun_prop
lemma cont (a : Idx) : Continuous (e a) := (smooth a).continuous
lemma wt_pos (a : Idx) : (0:ℝ) < wt a := by
  unfold wt mult
  split_ifs <;> norm_num

lemma C_mul (i j : ℕ) (x : ℝ) :
    C i x * C j x = (C (diff i j) x + C (i+j) x)/2 := by
  have hd : C (diff i j) x = cos (i*(π*x)-j*(π*x)) := by
    unfold C diff
    rcases le_total i j with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_mul,← neg_sub,cos_neg]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,sub_mul]
  rw [hd]
  simp only [C,Nat.cast_add,add_mul,cos_add,cos_sub]
  ring

lemma e_mul (a b : Idx) : e a * e b =
    (1/4:ℝ) • (e (diff a.1 b.1,diff a.2 b.2) + e (a.1+b.1,diff a.2 b.2) +
      e (diff a.1 b.1,a.2+b.2) + e (a.1+b.1,a.2+b.2)) := by
  ext x
  simp only [e,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  rw [mul_mul_mul_comm,C_mul,C_mul]
  ring

lemma C_cont (i : ℕ) : Continuous (C i) := by unfold C; fun_prop

lemma C_int (i : ℕ) : (∫ x in seg, C i x) = if i=0 then 1 else 0 := by
  rcases eq_or_ne i 0 with rfl|hi
  · simp [C,seg]
  rw [ite_eq_right hi,seg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simpa [Certificate.moment,C,mul_assoc] using Certificate.moment_one (Nat.pos_of_ne_zero hi)

lemma C_pair (i j : ℕ) : (∫ x in seg, C i x * C j x) =
    if i=j then (mult i:ℝ)⁻¹ else 0 := by
  simp_rw [C_mul]
  have hh (u : ℕ) : IntegrableOn (C u) seg := (C_cont _).integrableOn_Icc
  rw [integral_div,integral_add (hh _) (hh _),C_int,C_int]
  unfold diff mult
  split_ifs <;> first | omega | norm_num

lemma J_tensor {f g : Line} (hf : Continuous f) (hg : Continuous g) :
    J (fun p => f p.1 * g p.2) = (∫ x in seg, f x)*(∫ y in seg, g y) := by
  have hh := int (f:=fun p => f p.1 * g p.2)
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd))
  refine (setIntegral_prod (μ:=volume) (ν:=volume) _ (s:=seg) (t:=seg) hh).trans ?_
  simp_rw [integral_const_mul,integral_mul_const]

lemma orth (a b : Idx) : M (e a) (e b) = if a=b then (wt a:ℝ)⁻¹ else 0 := by
  rw [M,show e a*e b = fun p : Pt => (C a.1 p.1 * C b.1 p.1) * (C a.2 p.2 * C b.2 p.2) from
    funext fun _ => mul_mul_mul_comm ..,J_tensor (f:=fun x => C a.1 x*C b.1 x)
    (g:=fun y => C a.2 y*C b.2 y) ((C_cont _).mul (C_cont _)) ((C_cont _).mul (C_cont _)),
    C_pair,C_pair,wt,Nat.cast_mul,mul_inv]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

lemma e_norm (a : Idx) : M (e a) (e a) = (wt a:ℝ)⁻¹ := by simp [orth]

end Tangential.Rect
