module
public import Proofs.Pulse.Symmetry
public import Waves.Graph

/-! The second tangential derivative is strictly negative at a crest
and strictly positive at a periodic trough. -/
public noncomputable section
namespace Tangential
open Set
variable {W : Field} {V : Line} {T t d : ℝ}

lemma PositiveCell.end_hopf (hw : PositiveCell V W) (hV : IsUpper V) (hd : d ≠ 0)
    (hz : ∀ s, dy W (s,t) = 0)
    (hn : ∀ s z, (z-(t+d))^2 ≤ d^2 → dy W (s,z) ≤ 0)
    (hp : ∀ s z, (z-(t+d))^2 < d^2 → dy W (s,z) < 0) (s : ℝ) :
    0 < d * (-dy (dy W) (s,t)) := by
  let y := (s,t+d)
  let p := (s,t)
  have he : rad2 y p = d^2 := by unfold rad2 y p; dsimp; ring
  have hne : p ≠ y := fun h => by
    rw [h,rad2_self] at he
    exact (sq_pos_of_ne_zero hd).ne he
  have hf : ContDiff ℝ 2 (-dy W) := (c2 (dy_smooth (hw.smooth hV))).neg
  let K := fun x : Pt => 2*(V x.1-W x)
  have hc : Continuous K := continuous_const.mul
    ((hV.matched.1.continuous.comp continuous_fst).sub hw.1.1.continuous)
  have h1 (x : Pt) : (x.2-(t+d))^2 ≤ rad2 y x := le_add_of_nonneg_left (sq_nonneg _)
  have h2 (x : Pt) : lap (-dy W) x ≤ K x * (-dy W) x := by
    rw [lap_neg,Pi.neg_apply,Pi.neg_apply,hw.lap_dy_eq hV,mul_neg]
  have hh := hopf_continuous (z := p) (y := y) hf hc (by rw [Pi.neg_apply,hz s,neg_zero])
    hne (fun x hx => neg_nonneg.mpr (hn _ _ ((h1 x).trans (hx.trans_eq he))))
    (fun x hx => neg_pos.mpr (hp _ _ ((h1 x).trans_lt (hx.trans_eq he)))) (fun x _ => h2 x)
  rw [show y-p = d • ((0:ℝ),(1:ℝ)) by ext <;> simp [p,y],map_smul,
    ← dy_eq (hf.differentiable (by decide) p),
    show dy (-dy W) = -dy (dy W) from funext fun _ => deriv.neg] at hh
  exact hh

lemma WaveOrPulse.crest_pos (h : WaveOrPulse V W) (hV : IsUpper V) (s : ℝ) :
    0 < crestK W s := by
  obtain ⟨b,hb,hb'⟩ := h.interval hV
  have hz := (h.even hV).dy_zero (h.positive.1.1.differentiable (by decide))
  have hd : 0 < b/3 := by positivity
  refine pos_of_mul_pos_right (h.positive.end_hopf hV hd.ne' hz ?_ ?_ s) hd.le
  · intro u z h
    rcases eq_or_ne z 0 with rfl|hne
    · exact (hz u).le
    exact (hb' u z ⟨lt_of_le_of_ne (by nlinarith) hne.symm,by nlinarith⟩).le
  · intro u z h
    exact hb' u z ⟨by nlinarith,by nlinarith⟩

lemma Wave.trough_pos (h : Wave V W T) (hV : IsUpper V) (s : ℝ) :
    0 < kEnd W (T/2) s := by
  have ht := h.2.1
  have hd : 0 < T/6 := by positivity
  have hh : 0 < -(T/6)*(-dy (dy W) (s,T/2)) := by
    apply h.1.end_hopf hV (neg_ne_zero.mpr hd.ne') h.dy_half
    · intro u z hz
      rcases eq_or_ne z (T/2) with rfl|hne
      · exact (h.dy_half u).le
      exact (h.2.2.2.2 u z ⟨by nlinarith,lt_of_le_of_ne (by nlinarith) hne⟩).le
    · intro u z hz
      exact h.2.2.2.2 u z ⟨by nlinarith,by nlinarith⟩
  rw [neg_mul_neg] at hh
  exact pos_of_mul_pos_right hh hd.le

end Tangential

