module
public import Proofs.Counts.Infinite

/-! The same period on the covering plane carries infinitely many copies
of a nonconstant direction. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {f : Field} {T : ℝ}

lemma Period.zero_of_l2 (hp : Period f T) (ht : 0 < T) (hc : Continuous f)
    (hi : MemLp f 2) : f = 0 := by
  let S := fun a : ℝ => {x : Pt | x.2 ≤ a}
  have he : move T ⁻¹' S T = S 0 := by ext x; simp [S,move]
  have h0 : Disjoint (S 0) (belt 0 T) := disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  have h1 : S 0 ∪ belt 0 T = S T := by
    ext x
    change x.2 ≤ 0 ∨ 0 < x.2 ∧ x.2 ≤ T ↔ x.2 ≤ T
    constructor
    · rintro (h|h)
      · exact h.trans ht.le
      · exact h.2
    · exact fun h => or_iff_not_imp_left.mpr fun hh => ⟨lt_of_not_ge hh,h⟩
  have h2 := (move_preserving T).setIntegral_preimage_emb (move_embedding T)
    (fun x => f x ^ 2) (S T)
  rw [he] at h2
  have h3 : (∫ x in S 0, f x^2) = ∫ x in S T, f x^2 := by
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (congrFun hp x).symm)
  have h4 := setIntegral_union h0 (belt_meas 0 T)
    hi.integrable_sq.integrableOn hi.integrable_sq.integrableOn
  rw [h1,← h3,belt_open] at h4
  have hh : (∫ x in slab T, f x ^ 2) = 0 := by linarith
  have ha : Allowed (some T) f := ⟨ht,hp⟩
  apply ha.eq_zero hc
  have h5 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
    hi.integrable_sq.integrableOn).mp hh
  filter_upwards [h5] with x hx
  exact sq_eq_zero_iff.mp hx

lemma Least.varies (h : Least f T) : Varies f := by
  by_contra hn
  have h0 : ∀ s z t, f (s,z) = f (s,t) := by
    intro s z t
    exact not_ne_iff.mp fun he => hn ⟨s,z,t,he⟩
  have hh := h.2.2 (T/2) (half_pos h.1) (funext fun x => h0 _ _ _)
  linarith [h.1]

lemma Least.not_memLp (h : Least f T) (hf : ContDiff ℝ 2 f) : ¬ MemLp (dy f) 2 := by
  intro hi
  have hd := hf.differentiable (by decide)
  exact not_varies_of_dy hd ((h.2.1.dy hd).zero_of_l2 h.1 (diff_dy hf).continuous hi) h.varies

lemma Period.int_mul (hp : Period f T) (n : ℤ) : Period f (n*T) :=
  funext fun x => ((hp.fiber x.1).int_mul n) x.2

lemma Period.sub {a b : ℝ} (h : Period f a) (k : Period f b) : Period f (a-b) :=
  funext fun x => (h.fiber x.1).sub_period (k.fiber x.1) x.2

lemma Least.integer {t : ℝ} (h : Least f T) (ht : Period f t) :
    ∃ n : ℤ, t = n*T := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico h.1 t 0
  rw [zero_add,zsmul_eq_mul] at hn
  exact ⟨n,sub_eq_zero.mp (hn.1.eq_or_lt.resolve_right (fun hh =>
    hn.2.not_ge (h.2.2 _ hh (ht.sub (h.2.1.int_mul n))))).symm⟩

lemma Least.shift_iff (h : Least f T) (a b : ℝ) : shift f a = shift f b ↔ SameAngle T a b := by
  have he : shift f a = shift f b ↔ Period f (a-b) := by
    constructor
    · intro hh
      have he := congrArg (fun u => shift u (-b)) hh
      simpa only [Period,← shift_add,sub_self,shift_zero,add_comm (-b),← sub_eq_add_neg] using he
    · intro hh
      have h := congrArg (fun u => shift u b) hh
      simpa only [← shift_add,add_sub_cancel] using h
  rw [he]
  exact ⟨h.integer,by rintro ⟨n,e⟩; rw [e]; exact h.2.1.int_mul _⟩

end Tangential

