module
public import Proofs.EvenGap.Expanding

/-! Integrable majorants and the limits of both moments in the crossing estimate. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


variable {c : Cells} {l : ℕ → ℝ} {W : ℕ → Field} {f : Field} {v : Jet}

lemma envelope (hc : c.Planar) (hl : Tendsto l atTop atTop)
    (hw : ∀ n, Wave c.upper (W n) (2*l n)) :
    ∃ g : Field, Integrable g ∧ ∀ᶠ n in atTop, ∀ p ∈ slab (l n), W n p ^ 2 ≤ g p := by
  obtain ⟨B,hB,hb⟩ := hc.1.isUpper.amplitude_cap
  obtain ⟨A,hA,ha⟩ := hc.1.isUpper.uniform_decay hB one_pos
  obtain ⟨C,b,hC,hb',hh⟩ := hc.1.end_estimate hc.2.2.2.1
  have ht := hl.const_mul_atTop zero_lt_two
  have hi : Integrable (fun p : Pt =>
      (A*Real.exp (-1*|p.1|))*(C*Real.exp (-b*|p.2|))) :=
    ((exp_abs_int one_pos).const_mul A).mul_prod ((exp_abs_int hb').const_mul C)
  refine ⟨_,hi,?_⟩
  filter_upwards [ht.eventually hh] with n hn p hp
  have hi := (hw n).1
  have h1 := ha (W n) hi (fun x _ => (hi.2.1.le_sup x).trans (hb _ hi)) p
  have h2 := hn _ (Or.inl (hw n)) p (by
    change |p.2| ≤ 2*l n/2
    rw [abs_of_pos hp.1,mul_div_cancel_left₀ _ two_ne_zero]
    exact hp.2.le)
  rw [← sq_abs,sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

lemma moments (hc : c.Planar) (hl : Tendsto l atTop atTop)
    (hw : ∀ n, Wave c.upper (W n) (2*l n)) (hf : Tendsto W atTop (𝓝 f)) (h : StripTest H v) :
    Tendsto (fun n => moment (slab (l n)) (W n) (W n)) atTop (𝓝 (moment H f f)) ∧
    Tendsto (fun n => moment (slab (l n)) (W n) v.1) atTop (𝓝 (moment H f v.1)) := by
  obtain ⟨B,hB,hb⟩ := hc.1.isUpper.amplitude_cap
  obtain ⟨g,hi,hh⟩ := envelope hc hl hw
  have h0 n x := (((hw n).1.2.1.le_sup x).trans (hb _ (hw n).1))
  have hm (n) := (hw n).1.1.1.continuous
  have ht := tendsto_pi_nhds.mp hf
  have hb' (n) x : |W n x * W n x| ≤ B^2 := by
    rw [abs_mul,← sq]; exact pow_le_pow_left₀ (abs_nonneg _) (h0 _ _) 2
  constructor
  · apply expanding (F:=fun n x => W n x * (W n*W n) x) (f:=fun x => f x*(f*f) x) hl
      (fun n => ((hm n).mul ((hm n).mul (hm n))).aestronglyMeasurable)
      (hi.const_mul B).integrableOn _ (fun x => (ht x).mul ((ht x).mul (ht x)))
    filter_upwards [hh] with n hn x hx
    rw [abs_mul,Pi.mul_apply,← sq,abs_of_nonneg (sq_nonneg (W n x))]
    exact mul_le_mul (h0 n x) (hn x hx) (sq_nonneg _) hB.le
  · apply expanding (F:=fun n x => v.1 x*(W n*W n) x) (f:=fun x => v.1 x*(f*f) x) hl
      (fun n => h.2.1.1.aestronglyMeasurable.mul ((hm n).mul (hm n)).aestronglyMeasurable)
      (h.2.1.integrable_mass.add (hi.const_mul (B^2)).integrableOn) _
      (fun x => (tendsto_const_nhds.mul ((ht x).mul (ht x))))
    filter_upwards [hh] with n hn x hx
    rw [abs_mul,Pi.mul_apply,← sq,abs_of_nonneg (sq_nonneg (W n x))]
    have he : W n x ^ 2 ≤ B^2 := by simpa [sq,abs_mul,← sq_abs] using hb' n x
    have hh' := mul_le_mul he (hn x hx) (sq_nonneg _) (sq_nonneg B)
    change _ ≤ v.1 x^2 + B^2 * g x
    nlinarith only [hh',sq_nonneg (|v.1 x| - W n x^2),sq_abs (v.1 x),sq_nonneg (v.1 x),
      sq_nonneg (W n x ^ 2)]

end Tangential.EvenGap

