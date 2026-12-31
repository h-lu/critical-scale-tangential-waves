module
public import Proofs.IndexLimit.Periods

/-! Restoring the crest phase once, before counting complete periods. The initial interval has bounded cost. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

lemma defect (hP : 0 < P) (hm : 1 ≤ m) (hb : 0 ≤ b) (N : ℕ)
    (he : 2 + (2/P)*b + N ≤ ε*(b+m*P)) :
    (2/P-ε)*(b+m*P) ≤ ((2*m-2:ℕ):ℝ) ∧
    ((N+m*2:ℕ):ℝ) ≤ (2/P+ε)*(b+m*P) := by
  have h₀ : 2 ≤ 2*m := by omega
  have hx : 2/P*(b+(m:ℝ)*P) = (2/P)*b+2*m := by field_simp
  rw [Nat.cast_sub h₀]
  push_cast
  have h := mul_nonneg (div_pos (by norm_num : (0:ℝ) < 2) hP).le hb
  constructor <;> linarith only [he,h,hx,Nat.cast_nonneg (α:=ℝ) N]

lemma Near.translated (w : Near F (c.U W)) (hc : c.Planar) (hw : Wave c.upper Y P)
    (hy : Translate W Y) (hε : 0 < ε) (A₀ : ℝ) : Attains F A₀ (2/P) ε := by
  obtain ⟨a,rfl⟩ := hy
  have hp := hw.2.1
  obtain ⟨k,hk⟩ := exists_nat_gt (a/P)
  let b := k*P-a
  have hb : 0 < b := sub_pos.mpr ((div_lt_iff₀ hp).mp hk)
  have ht : shift (c.U (shift Y a)) b = c.U Y := by
    change c.U (shift (shift Y a) b) = _
    rw [← shift_add,show b+a = k*P from sub_add_cancel _ _,
      show shift Y (k*P) = Y from Repeat.repeat_period hw.2.2.1 rfl]
  have hm : Matched (shift (c.U (shift Y a)) b) := by
    rw [ht]
    exact (hc.1.matched_iff _).mpr (.inr hw.1)
  have h := w.slide b hm
  rw [ht] at h
  obtain ⟨N,hN⟩ := w.remainders hc.1 hb
  obtain ⟨m,hm,ha,he⟩ := counts hp hb.le hε (2+(2/P)*b+N) A₀
  obtain ⟨hl,hu⟩ := defect hp hm hb.le N he
  obtain ⟨δ,hd,hr⟩ := IndexStrip.wave hc hw
  have hper : Period (c.U Y) P := (show Allowed (some P) Y from
    ⟨hp,hw.2.2.1⟩).sub_line c.upper |>.2
  refine ⟨_,ha,_,_,hl,hu,?_⟩
  filter_upwards [hN,h.lower (buffer (wave_grid hc.1 hw (m:=m) (n:=2*m-2) rfl (by omega))),
    h.upper_many hper hp hd hr m] with i h₁ h₂ h₃
  have hn := Data.lower_at one_pos h₂
  have hh := Data.upper_at one_pos h₃
  rw [one_mul] at hn hh
  have hle : b ≤ b+m*P := le_add_of_nonneg_right (by positivity)
  refine ⟨?_,(h₁ 0 b hb.le (by simp)).add hh hb.le hle⟩
  simpa only [zero_add] using (Data.Lower.zero (F i) 0 b).add hn hb.le hle

end Tangential.IndexLimit
