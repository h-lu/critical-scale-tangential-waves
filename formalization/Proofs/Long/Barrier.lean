module
public import Proofs.Long.Limit

/-! Exponential comparison between consecutive crests by the sum of
two exact one-dimensional exponential solutions. -/
public noncomputable section
namespace Tangential
open Set Filter
variable {f W : Field} {T R b B : ℝ} {V : Line}

lemma strip_exponential (hf : ContDiff ℝ 2 f) (hB : 0 < B) (hb : 0 < b)
    (hm : ∀ x, f x ≤ B)
    (he : ∀ x, R ≤ x.1 → x.1 ≤ T-R → b^2 * f x ≤ lap f x)
    (p : Pt) (hp : p.1 ≤ T/2) :
    f p ≤ (2*B*Real.exp (b*R))*Real.exp (-b*p.1) := by
  let g := liftLine (expLine B (b*R) (-b))
  let k := liftLine (expLine B (b*R-b*T) b)
  have hg (x) : 0 < g x := mul_pos hB (Real.exp_pos _)
  have hk (x) : 0 < k x := mul_pos hB (Real.exp_pos _)
  have heq : (2*B*Real.exp (b*R))*Real.exp (-b*p.1) = 2*g p := by
    rw [mul_assoc,mul_assoc,← Real.exp_add]; rfl
  rw [heq]
  by_cases h : R ≤ p.1
  · have h1 : ContDiff ℝ 2 g := contDiff_line (by unfold expLine; fun_prop)
    have h2 : ContDiff ℝ 2 k := contDiff_line (by unfold expLine; fun_prop)
    have h12 : ContDiff ℝ 2 (g+k) := h1.add h2
    have h3 : ContDiff ℝ 2 (f-(g+k)) := hf.sub h12
    have h4 : k p ≤ g p := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB.le
      nlinarith only [hp,hb]
    have hh : (f-(g+k)) p ≤ 0 := by
      refine compare_nonpos (closed_strip R (T-R)) h3.continuous.continuousOn
        (fun _ _ => h3.contDiffAt) ⟨B,fun x _ =>
          (sub_le_self _ (add_pos (hg x) (hk x)).le).trans (hm x)⟩ ?_ ?_ p
        ⟨h,by linarith only [h,hp]⟩
      · intro x hx hn
        change f x - (g x + k x) ≤ 0
        rcases hx.1.eq_or_lt with ha|ha
        · have hh : g x = B := by
            simp only [g,liftLine,expLine,ha,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
          linarith only [hh,hm x,hk x]
        rcases hx.2.eq_or_lt with ha'|ha'
        · have hh : k x = B := by
            simp only [k,liftLine,expLine,ha',show b*R-b*T + b*(T-R) = 0 by ring,Real.exp_zero,mul_one]
          linarith only [hh,hm x,hg x]
        exact (hn (in_strip ha ha')).elim
      intro a ha
      refine ⟨b^2*a,by positivity,fun x hx hx' => ?_⟩
      have hh := interior_subset hx
      have hle := he x hh.1 hh.2
      have hl : lap g x = b^2*g x := by unfold g; rw [expLine_lap,neg_sq]; rfl
      have hl' : lap k x = b^2*k x := expLine_lap ..
      have ha' := mul_le_mul_of_nonneg_left hx' (sq_nonneg b)
      rw [lap_sub hf.contDiffAt h12.contDiffAt,lap_add h1.contDiffAt h2.contDiffAt,hl,hl']
      simp only [Pi.sub_apply,Pi.add_apply] at ha'
      linarith only [hle,ha']
    change f p - (g p + k p) ≤ 0 at hh
    linarith only [hh,h4]
  have h' : B ≤ g p := by
    apply le_mul_of_one_le_right hB.le
    rw [Real.one_le_exp_iff]
    nlinarith only [lt_of_not_ge h,hb]
  linarith only [hm p,h',hB]

end Tangential
