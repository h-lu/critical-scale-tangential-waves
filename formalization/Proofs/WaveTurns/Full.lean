module
public import Proofs.Turns.Zeros
public import Proofs.Extrema
public import Waves.Quantization

/-! One minimum for each full positive turn of the differentiated trace, including a crossing at the origin. -/
@[expose] public noncomputable section
namespace Tangential.WaveTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open Turns Deformation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ}  {x : Pt} {Z : Pt}

variable {f q θ : Line} {X Y : ℝ → Pt} {i j : ℕ} {L C B e : ℝ} {v : ℝ → ℂ}

def rounds (v : ℝ → ℂ) : Line := fun t => Turns.phase v t / 2

lemma upright (hv : Lift (Turns.data 1 q) v) (t : ℝ) :
    q t = 0 ∧ 0 < deriv q t ↔ ∃ k : ℤ, rounds v t = k := by
  have he : deriv q t = exp (v t).re * cos (v t).im := by
    have hd := (congrArg Complex.re (hv.val t)).symm.trans (Complex.exp_re _)
    simpa only [Turns.number,Turns.data,one_mul] using hd
  rw [hv.vanish,he]
  have hh : rounds v t = (v t).im / (2*π) := by
    rw [rounds,Turns.phase,div_div,mul_comm]
  constructor
  · rintro ⟨hs,hc⟩
    have hp := pos_of_mul_pos_right hc (exp_pos _).le
    have h₁ : cos (v t).im = 1 := by nlinarith only [sin_sq_add_cos_sq (v t).im,hs,hp]
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h₁
    exact ⟨k,by rw [hh,div_eq_iff (by positivity)]; exact hk.symm⟩
  rintro ⟨k,hk⟩
  rw [hh,div_eq_iff (by positivity)] at hk
  rw [hk,cos_int_mul_two_pi,mul_one]
  refine ⟨sin_eq_zero_iff.mpr ⟨2*k,?_⟩,exp_pos _⟩
  push_cast
  ring

lemma full_cross (hv : Lift (Turns.data 1 q) v) (hd : Differentiable ℝ q)
    (hn : ∀ x, Turns.data 1 q x ≠ 0) (k : ℤ) : Cross (rounds v) k := by
  intro y hy
  have he : Turns.phase v y = ((2*k:ℤ):ℝ) := by
    rw [rounds] at hy
    push_cast
    linarith
  filter_upwards [hv.cross one_pos hd hn (2*k) y he] with x hx
  unfold rounds
  linarith only [hx]

lemma increment (hl : Loop L X) (hv : Lift X v) (ht : turns L X = 2*n) :
    ∃ k : ℤ, k.toNat = n ∧ rounds v L = rounds v 0 + k := by
  obtain ⟨k,hk⟩ := hl.increment hv
  refine ⟨k,?_,?_⟩
  · rw [hl.count hv,Complex.sub_im,sub_div] at ht
    change ⌊Turns.phase v L - Turns.phase v 0⌋.toNat = _ at ht
    rw [hk,add_sub_cancel_left,Int.floor_intCast] at ht
    omega
  unfold rounds
  rw [hk]
  push_cast
  ring

open Classical in
def mark (f : Line) : Line := fun x => if IsLocalMin f x then 0 else 1

lemma minima (hL : 0 < L) (hf : ContDiff ℝ ∞ f)
    (hl : Loop L (Turns.data 1 (deriv f)))
    (ht : turns L (Turns.data 1 (deriv f)) = 2*n) : Minima f L n := by
  obtain ⟨v,hv⟩ := hl.exists_lift
  obtain ⟨k,hk,he⟩ := increment hl hv ht
  have hd := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  have hz : Counts (mark f) (rounds v) := by
    refine ⟨((Complex.continuous_im.comp hv.cont).div_const _).div_const _,
      fun t => ?_,full_cross hv hd hl.nz⟩
    rw [← upright hv]
    simp only [mark,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
    constructor
    · intro hm
      have ha := hm.deriv_eq_zero
      exact ⟨ha,(OAI.DeGiorgi.second_deriv_nonneg_of_local_min hf.continuous.continuousAt hm).lt_of_ne
        (simple (hl.nz t) ha).symm⟩
    exact fun h => isLocalMin_of_deriv_deriv_pos h.2 h.1 hf.continuous.continuousAt
  have ha := hz.count hL he
  rw [hk] at ha
  simpa only [Minima,zeros,mark,ite_eq_left_iff,one_ne_zero,imp_false,not_not] using ha

end Tangential.WaveTurns
