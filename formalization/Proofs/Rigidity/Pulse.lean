module
public import Proofs.Rigidity.Shift

/-! Uniqueness up to translation by aligning tails. -/
public noncomputable section
namespace Tangential
open Set Data
variable {w u : Field} {c : Cells}

lemma Translate.of_shifts {x y : ℝ} (he : shift w x = shift u y) : Translate w u := by
  refine ⟨-x+y,?_⟩
  rw [shift_add,← he,← shift_add,neg_add_cancel,shift_zero]

namespace Cells.Lines
variable (hc : c.Lines) (hr : c.RankBounds)
include hc hr

theorem align (hw : c.NormalizedDeficit w) (hu : c.NormalizedDeficit u)
    (hwp : ∀ x, 0 < w x) (hup : ∀ x, 0 < u x) (hf : Fades w) (hg : Fades u) :
    Translate w u := by
  obtain ⟨A,hA,ha⟩ := hw.pick hc hwp hf
  obtain ⟨B,hB,hb⟩ := hu.pick hc hup hg
  obtain ⟨x,hx,h1⟩ := ha (min A B) ⟨lt_min hA hB,min_le_left ..⟩
  obtain ⟨y,hy,h2⟩ := hb (min A B) ⟨lt_min hA hB,min_le_right ..⟩
  have bg : Background c (shift w x) (shift u y) := ⟨hc,hr,hw.shift x,hu.shift y⟩
  apply Translate.of_shifts (x := x) (y := y)
  apply sub_eq_zero.mp
  apply bg.one (bg.left.subtract bg.right le_rfl) (z := 0)
  · intro t ht s
    simp only [meanPotential,Pi.sub_apply,liftLine,shift]
    linarith only [hc.V_min s,h1 t ht s,h2 t ht s]
  · have he := congrArg Prod.fst
      (observe_sub (bg.left.reg hc (le_refl 0)) (bg.right.reg hc (le_refl 0)) 0)
    simp only [data_eq,Prod.fst_sub] at he
    rw [he,sub_eq_zero]
    simpa only [observe,dot,row,shift,zero_add] using hx.trans hy.symm

theorem pulses_translate (hw : Pulse c.upper w) (hu : Pulse c.upper u) : Translate w u := by
  obtain ⟨t,he⟩ := hc.align hr (hc.normalized hw.1) (hc.normalized hu.1)
    (fun x => div_pos (hw.1.2.2 _) hc.v₀_pos) (fun x => div_pos (hu.1.2.2 _) hc.v₀_pos)
    (hw.fades hc) (hu.fades hc)
  have hh := congrArg c.unscale he
  rw [hc.unscale_shift,hc.unscale_normalized,hc.unscale_normalized] at hh
  exact ⟨_,hh⟩

theorem pulse_unique (hw : Pulse c.upper w) (hu : Pulse c.upper u)
    (h1 : Centered w) (h2 : Centered u) : w = u := by
  obtain ⟨t,rfl⟩ := hc.pulses_translate hr hw hu
  rw [(hu.center hc.isUpper).unique h1 (show Centered (shift u 0) by simpa),shift_zero]

end Cells.Lines
end Tangential

