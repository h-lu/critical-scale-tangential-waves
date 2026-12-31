module
public import Proofs.Rank.Chord

/-! The cost of replacing a primitive with the chord through its endpoints.
The two halves use opposite constant comparison slopes. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set MeasureTheory

structure Path (v d : Line) : Prop where
  cont : Continuous v
  der : MemLp d 2
  diff : ∀ a b, ∫ x in a..b, d x = v b-v a

variable {v d : Line} {a b : ℝ}
lemma Path.dint (h : Path v d) (a b : ℝ) : IntervalIntegrable d volume a b :=
  intervalIntegrable_iff.mpr (((h.der.locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma Path.sq (h : Path v d) : Integrable (fun x => d x^2) :=
  (memLp_two_iff_integrable_sq h.der.aestronglyMeasurable).mp h.der

lemma Path.dev (h : Path v d) (a b m : ℝ) :
    IntervalIntegrable (fun x => (d x-m)^2) volume a b := by
  simp_rw [sub_sq]
  exact ((h.sq.intervalIntegrable).sub (((h.dint a b).const_mul _).mul_const _)).add
    intervalIntegrable_const

lemma Path.split (h : Path v d) (a b m : ℝ) :
    (∫ x in a..b, (d x-m)^2) =
      (∫ x in a..b, d x^2) - 2*(v b-v a)*m + (b-a)*m^2 := by
  simp_rw [sub_sq]
  rw [intervalIntegral.integral_add ((h.sq.intervalIntegrable).sub
      (((h.dint a b).const_mul _).mul_const _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h.sq.intervalIntegrable (((h.dint a b).const_mul _).mul_const _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,h.diff,smul_eq_mul]

lemma Path.lb (h : Path v d) (hab : a ≤ b) (m k : ℝ) :
    2*k*(v b-v a-(b-a)*m)-(b-a)*k^2 ≤ ∫ x in a..b, (d x-m)^2 := by
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun x => (d x-(m+k))^2)
    (fun _ _ => sq_nonneg _)
  rw [h.split] at hn ⊢
  linarith only [hn]

lemma Path.point (h : Path v d) (a : ℝ) {x : ℝ} (hx : x ∈ Icc a (a+1/96)) :
    384*(v x-chord a (v a) (v (a+1/96)) x)^2 ≤
      ∫ y in a..a+1/96, (d y-slope (v a) (v (a+1/96)))^2 := by
  let m := slope (v a) (v (a+1/96))
  let k := 192*(v x-chord a (v a) (v (a+1/96)) x)
  have h1 := h.lb hx.1 m k
  have h2 := h.lb hx.2 m (-k)
  have hh := add_le_add h1 h2
  rw [intervalIntegral.integral_add_adjacent_intervals (h.dev _ _ _) (h.dev _ _ _)] at hh
  unfold m k chord slope at *
  linarith only [hh]

lemma Path.reserve (h : Path v d) (a : ℝ) :
    (1/96)*slope (v a) (v (a+1/96))^2 +
      (∫ x in Ioc a (a+1/96), 36864*(v x-chord a (v a) (v (a+1/96)) x)^2) ≤
        ∫ x in Ioc a (a+1/96), d x^2 := by
  let m := slope (v a) (v (a+1/96))
  have hab : a ≤ a+1/96 := by linarith
  let R := ∫ y in a..a+1/96, (d y-m)^2
  have he : (∫ x in a..a+1/96, 36864*(v x-chord a (v a) (v (a+1/96)) x)^2) ≤
      ∫ _ in a..a+1/96, 96*R := by
    have hcc := h.cont
    apply intervalIntegral.integral_mono_on hab
      ((continuous_const.mul ((hcc.sub (chord_cont _ _ _)).pow 2)).intervalIntegrable _ _)
      intervalIntegrable_const
    intro x hx
    have hp : 384*(v x-chord a (v a) (v (a+1/96)) x)^2 ≤ R := h.point a hx
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply]
    linarith only [hp]
  unfold R m at he
  rw [intervalIntegral.integral_const,smul_eq_mul,h.split,
    intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at he
  unfold slope at *
  linarith only [he]

end Tangential.Rank
