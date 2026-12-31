module
public import Proofs.Spectral.Words

/-! Every decoded residual is a difference of two concrete integer
matrix entries. All bounds here are worst-case estimates. -/
@[expose] public section
namespace Tangential.Spectral.Plan
open Certificate Finset
variable {p : Plan} {i j : ℕ}

def gramEntry (p : Plan) (i j : ℕ) :=
  ∑ l ∈ range p.n, (weight l * comp p.b l i * comp p.b l j - p.root l i * p.root l j)

def entry (p : Plan) (i j : ℕ) :=
  9*scale*((if i = j then p.diag i else 0) + comp p.b i j) -
    scale*comp p.c i j + p.vec i*p.vec j + p.gramEntry i j

lemma gram_eq (p : Plan) (i : ℕ) : p.gram i = word (p.gramEntry i) p.n := by
  simp only [gram,word_eq,sumZ_eq,gramEntry,mul_sum,sum_mul,sub_mul,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma residual_eq (hi : i < p.n) : p.residual i = word (p.entry i) p.n := by
  rw [residual,gram_eq]
  simp only [entry,word_eq,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,
    ite_mul,zero_mul,mul_assoc,← mul_sum,sum_ite_eq,ite_eq_left (mem_range.mpr hi)]

lemma gram_bound (hn : p.n ≤ 200) (i j : ℕ) : |p.gramEntry i j| ≤ 10^40 := by
  have hw (l : ℕ) : |weight l| ≤ 4 := abs_le.mpr ⟨by linarith [(weight_range l).1],
    (weight_range l).2⟩
  rw [gramEntry]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ l, |weight l * comp p.b l i * comp p.b l j - p.root l i * p.root l j| ≤
      (4*10^36+4*10^34:ℤ) := by
    intro l
    refine (abs_sub ..).trans ?_
    simp only [abs_mul,root]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul (mul_le_mul (hw _) (comp_bound ..) (abs_nonneg _) (by norm_num))
        (comp_bound ..) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul (decode_bound ..) (decode_bound ..) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  apply le_trans (sum_le_sum fun l _ => h l)
  rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (p.n:ℤ) ≤ 200 := by exact_mod_cast hn
  linarith

lemma entry_bound (hn : p.n ≤ 200) (hd : |p.diag i| ≤ 10^18) (j : ℕ) :
    |p.entry i j| ≤ 10^41 := by
  have hx : |if i = j then p.diag i else 0| ≤ 10^18 := by split <;> first | exact hd | norm_num
  have hv := mul_le_mul (decode_bound p.v i) (decode_bound p.v j) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hv
  rw [entry,vec,scale,quant,abs_le]
  have hs := abs_le.mp (gram_bound hn i j)
  have hb := abs_le.mp (comp_bound p.b i j)
  have hc := abs_le.mp (comp_bound p.c i j)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  constructor <;> linarith only [hs.1,hs.2,hb.1,hb.2,hc.1,hc.2,h₁,h₂,h₃,h₄]

theorem Ready.error (h : p.Ready) (hn : p.n ≤ 200) (hi : i < p.n) (hj : j < p.n) :
    |p.entry i j| ≤ 10^19 := by
  have hr := h i hi
  simp only [check,testWord,Bool.and_eq_true,decide_eq_true_eq,every_spec] at hr
  have hd : |p.diag i| ≤ 10^18 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hr.1
  have hh := hr.2 j hj
  rw [residual_eq hi,word_digit hn hj (fun l _ => entry_bound hn hd l)] at hh
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

end Tangential.Spectral.Plan
