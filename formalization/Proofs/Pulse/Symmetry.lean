module
public import Proofs.Pulse.Slide

/-! Evenness, strict tangential monotonicity and unique centering of pulses. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {V : Line} {W : Field} {a b : ℝ}

lemma period_of_mirrors (ha : ∀ s z, W (s,z) = W (s,2*a-z))
    (hb : ∀ s z, W (s,z) = W (s,2*b-z)) : Period W (2*(b-a)) := by
  funext x
  have h := (ha x.1 x.2).trans (hb x.1 (2*a-x.2))
  rw [show 2*b-(2*a-x.2) = x.2+2*(b-a) by ring] at h
  exact h.symm

namespace Pulse
variable (h : Pulse V W) (hV : IsUpper V)
include h hV

theorem mirror : ∃ a, (∀ s z, W (s,z) = W (s,2*a-z)) ∧
    ∀ s z : ℝ, a < z → dy W (s,z) < 0 := by
  obtain ⟨a,ha,hg⟩ := SlideZ.last h.1 hV (h.decays hV)
  refine ⟨a,ha,fun s z hz => ?_⟩
  have hz' := hg (mem_Ici.mpr hz.le)
  rcases SlideZ.alternative h.1 hV hz' with he|he
  · exact (h.aperiodic hV (by linarith : 0 < 2*(z-a)) (period_of_mirrors ha he)).elim
  exact SlideZ.slope h.1 hV hz' he s

omit h hV in
lemma peak (hw : Pulse V W) (ha : ∀ s z, W (s,z) = W (s,2*a-z))
    (hd : ∀ s z : ℝ, a < z → dy W (s,z) < 0) (s z : ℝ) (hz : z ≠ a) :
    W (s,z) < W (s,a) := by
  have aux (t : ℝ) (ht : a < t) : W (s,t) < W (s,a) := by
    obtain ⟨x,hx,he⟩ := mv_step (u := fun y => W (s,y)) (v := fun y => dy W (s,y))
      (fun y _ => slice_y (hw.1.1.1.differentiable (by decide)) (s,y)) ht
    exact sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr ht) (hd s _ hx.1)))
  rcases lt_or_gt_of_ne hz with hz|hz
  · exact (ha s z).trans_lt (aux _ (by linarith))
  exact aux _ hz

theorem center : ∃! a : ℝ, Centered (Tangential.shift W a) := by
  obtain ⟨a,ha,hd⟩ := h.mirror hV
  have hm (x : Pt) : W x ≤ W (0,a) := by
    apply (h.1.max_normal hV x.1 x.2).trans
    rcases eq_or_ne x.2 a with he|he
    · rw [he]
    exact (h.peak ha hd _ _ he).le
  refine ⟨a,⟨0,fun x => ?_⟩,?_⟩
  · simpa only [Tangential.shift,zero_add] using hm (x.1,x.2+a)
  rintro b ⟨s,hs⟩
  by_contra hb
  have hh := hs (s,a-b)
  simp only [Tangential.shift,sub_add_cancel,zero_add] at hh
  exact (h.peak ha hd _ _ hb).not_ge hh

theorem shape (hc : Centered W) : EvenZ W ∧ ∀ s z : ℝ, 0 < z → dy W (s,z) < 0 := by
  obtain ⟨a,ha,hd⟩ := h.mirror hV
  obtain ⟨s,hs⟩ := hc
  have he : a = 0 := by
    by_contra hn
    exact (h.peak ha hd s 0 (Ne.symm hn)).not_ge (hs (s,a))
  subst a
  exact ⟨fun s z => by simpa using (ha s z).symm,hd⟩

theorem translate_centered : ∃ Q, Pulse V Q ∧ Centered Q ∧ Translate W Q := by
  obtain ⟨a,ha,_⟩ := h.center hV
  exact ⟨_,h.shift a,ha,-a,by rw [← shift_add,neg_add_cancel,shift_zero]⟩

end Pulse

namespace WaveOrPulse
variable (h : WaveOrPulse V W)
include h
lemma positive : PositiveCell V W := by
  rcases h with ⟨_,h⟩|⟨h,_⟩ <;> exact h.1
lemma centered (hV : IsUpper V) : Centered W := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · exact h.centered hV
  exact h
lemma even (hV : IsUpper V) : EvenZ W := by
  rcases h with ⟨_,h⟩|⟨h,hc⟩
  · exact h.2.2.2.1
  exact (h.shape hV hc).1
lemma interval (hV : IsUpper V) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, ∀ z ∈ Ioo 0 d, dy W (s,z) < 0 := by
  rcases h with ⟨L,h⟩|⟨h,hc⟩
  · exact ⟨_,half_pos h.2.1,h.2.2.2.2⟩
  exact ⟨1,one_pos,fun s z hz => (h.shape hV hc).2 s z hz.1⟩
end WaveOrPulse
end Tangential

