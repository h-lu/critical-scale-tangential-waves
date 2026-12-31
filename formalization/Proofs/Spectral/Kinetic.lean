module
public import Proofs.Spectral.Residual
public import Proofs.Spectral.Profile

/-! Ordering of the Neumann modes and downward rounding of the
diagonal term at the left frequency. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Real Certificate Set

def index (i : ℕ) : Rect.Idx := (i%13,i/13)

lemma index_inj : Function.Injective index := by
  intro i j h
  simp only [index,Prod.mk.injEq] at h
  omega

lemma weight_eq (i : ℕ) : (weight i:ℝ) = (Rect.wt (index i):ℝ) := by
  have he (j : ℕ) : (mult j:ℝ) = (Rect.mult j:ℝ) := by
    unfold mult Rect.mult
    by_cases h : j = 0 <;> simp [h]
  rw [weight,Int.cast_mul,he,he,Rect.wt,Nat.cast_mul]
  rfl

lemma weight_abs (i : ℕ) : |Rect.weights index i| ≤ 4 := by
  rw [Rect.weights,abs_of_pos (Rect.wt_pos _),← weight_eq]
  exact_mod_cast (weight_range i).2

lemma S : (Spectral.scale:ℝ) = 400000000000000 := by norm_num [scale,quant]

namespace Plan
variable {p : Plan}

def freq (p : Plan) : ℝ := p.lo / 1000
def shift (p : Plan) : ℝ := p.z / 100000

lemma low (hp : 0 < p.lo) (ht : 4500 ≤ p.lo * Int.ofNat p.height) :
    ∀ a, Rect.val p.freq a < 81/4 → ∃ j ∈ Finset.range p.n, index j = a := by
  rintro ⟨x,y⟩ h
  rw [Int.ofNat_eq_natCast] at ht
  rify at hp ht
  change (x:ℝ)^2*π^2/81 + (y:ℝ)^2*p.freq^2 < 81/4 at h
  have hx : x < 13 := by
    by_contra! hn
    have hu : (13:ℝ) ≤ x := by exact_mod_cast hn
    have hv := mul_le_mul (pow_le_pow_left₀ (by norm_num) hu 2)
      (pow_le_pow_left₀ (by norm_num) pi_lo.le 2) (by positivity) (by positivity)
    linarith only [h,hv,mul_nonneg (sq_nonneg (y:ℝ)) (sq_nonneg p.freq)]
  have hy : y < p.height := by
    by_contra! hn
    have hh := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hp.le)
    have hh' : (9:ℝ)/2 ≤ y * p.freq := by rw [freq]; linarith
    have hv := pow_le_pow_left₀ (by norm_num) hh' 2
    rw [mul_pow] at hv
    linarith only [h,hv,mul_nonneg (sq_nonneg (x:ℝ)) (sq_nonneg π)]
  refine ⟨x+13*y,Finset.mem_range.mpr ?_,?_⟩
  · unfold n
    omega
  simp only [index,Prod.mk.injEq]
  omega

lemma lower_round (p : Plan) (i : ℕ) :
    4000000000 ≤ (scale:ℝ)*Rect.kinetic p.freq p.shift index i - p.diag i := by
  let x := i%13
  let y := i/13
  let z := (x:ℤ)^2*(Certificate.Q-1)+(y:ℤ)^2*p.lo^2*10^12-p.z*10^13
  have hw : 0 < weight i := by linarith [(weight_range i).1]
  have hx : p.diag i + 4000000000 = z / (2500*weight i) := by
    rw [diag,sub_add_cancel]
    rfl
  have hd : (p.diag i+4000000000)*(2500*weight i) ≤ z := by
    rw [hx]; exact Int.ediv_mul_le _ (by positivity)
  have hh : (Certificate.Q:ℝ) - 1 ≤ 10^18*π^2/81 := by
    norm_num [Certificate.Q]
    linarith only [pow_le_pow_left₀ (by norm_num) pi_lo.le 2]
  dsimp only [z] at hd
  rify at hw hd
  rw [S,le_sub_iff_add_le,Rect.kinetic,← weight_eq,inv_mul_eq_div,← mul_div_assoc,
    le_div_iff₀ hw]
  change _ ≤ 400000000000000 * ((x:ℝ)^2*π^2/81 + (y:ℝ)^2*((p.lo:ℝ)/1000)^2 -
    (p.z:ℝ)/100000)
  linarith only [hd,mul_le_mul_of_nonneg_left hh (sq_nonneg (x:ℝ))]

end Plan
end Tangential.Spectral
